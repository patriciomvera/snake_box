import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36500 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3440973) (lf 891790796243042318) (lf 548869)) (node (lf 125906229469349) (lf 1144039658738401380) (lf 8560226086891635212320) (lf 125906229469349)) (node (lf 15638143177) (lf 131949449314358) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738633) (lf 124804905009178) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3252619) (lf 6789149498030877360148) (lf 10403029131)) (node (lf 97318390292645) (lf 981879282807242796) (lf 8560172052492199690288) (lf 97318390292645)) (node (lf 123709085556881) (lf 963882478497087564) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927759) (lf 124807857881148) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 837768495797583924) (lf 6789149499130388987926) (lf 1220629)) (node (lf 1098979476296319124) (lf 131948912214062) (lf 8560262132181328658494) (lf 1098979476296319124)) (node (lf 123159866687640) (lf 125352379449428) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121147479) (lf 7674521151578461880332) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241394709) (lf 126450682937349) (lf 7010555466210603302938) (lf 6241394709)) (node (lf 12819243169) (lf 9371927873127721943092) (lf 12819243169) (lf 12819243169)) (node (lf 53332555735073) (lf 1022424876948422668) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211543) (lf 8117234003248553295886) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3473749) (lf 8117450176030667472910) (lf 1335443)) (node (lf 126455112851590) (lf 1144046255204073479) (lf 990882084149493796) (lf 126455112851590)) (node (lf 51132458639373) (lf 1144016568389845050) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992018976014504) (lf 1022424878290599968) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112711552868493) (lf 3383707) (lf 936830091722719252) (lf 112711552868493)) (node (lf 34637770711055) (lf 9371972904725949218860) (lf 1044936275599523896) (lf 34637770711055)) (node (lf 14430134467) (lf 1144026463994839116) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 124807723860036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117657945956486) (lf 117656804573238) (lf 7674674279463350894614) (lf 117657945956486)) (node (lf 1515577) (lf 125352379449390) (lf 8560280150977884684358) (lf 1515577)) (node (lf 1126020317460381850) (lf 8855464093750886432854) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66527500640313) (lf 720652910220017676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612443) (lf 125353386082388) (lf 84668704063514) (lf 6375612443)) (node (lf 1613893) (lf 1026922976333217846) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 1022424877082640398) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162407) (lf 8559964868217642598414) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3490139) (lf 7010438369321756573716) (lf 1171591)) (node (lf 15637749927) (lf 1144008871808188460) (lf 828753597209968678) (lf 15637749927)) (node (lf 130306155323533) (lf 9371927876426256826426) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 1022438072698765348) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 1026915279751708679) (lf 8117504222524730900500) (lf 2214731791)) (node (lf 11879686313) (lf 5637586990) (lf 990893079400251448) (lf 11879686313)) (node (lf 52232775721031) (lf 1144034160575987790) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 138003474006108) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 102263641718842) (lf 882787996645490710) (lf 14563877015)) (node (lf 105015911211163) (lf 1080962874132054068) (lf 105015911211163) (lf 105015911211163)) (node (lf 761933) (lf 1080983765390327898) (lf 761933) (lf 761933)) (node (lf 1148555360443678910) (lf 828739301277106188) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375858191) (lf 1080981567239487574) (lf 8560280126788628873242) (lf 6375858191)) (node (lf 56630687948871) (lf 131948912164918) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 1022421578950361108) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309873) (lf 7231844330904412749838) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3539303) (lf 6493974571253223391252) (lf 1253511)) (node (lf 12550758563) (lf 1026915279751790636) (lf 990883183795601446) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 112155823816780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 1022424879364341808) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 9060335662) (lf 6125039690877872898070) (lf 11879587985)) (node (lf 12550824083) (lf 1144016568389681198) (lf 108857959956540) (lf 12550824083)) (node (lf 1108004270018969750) (lf 1080981565829988436) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007157) (lf 5903624713299868942348) (lf 2007157) (lf 2007157))) (node (node (lf 119857170497674) (lf 963882479503720524) (lf 7231844337501482516506) (lf 119857170497674)) (node (lf 499757) (lf 98961684283444) (lf 499757) (lf 499757)) (node (lf 8523604059) (lf 9372026978707803340900) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 882782499087351820) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 123153356161031) (lf 855771894291857440) (lf 12013838499)) (node (lf 7047028807) (lf 1026940568519524406) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 1022424877619511318) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 7674593210272011567118) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 78071634296846) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 126451891093509) (lf 1044923081460269088) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 918836584202731578) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404901) (lf 1022431474957811738) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3449251) (lf 6789194534027151147028) (lf 11476787339)) (node (lf 130304007577765) (lf 94566053740588) (lf 936845485825196080) (lf 130304007577765)) (node (lf 1080987069898653896) (lf 981896877006602316) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7449731119) (lf 124809334456380) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 1080962875676033076) (lf 7969741119849947774998) (lf 810731505810817156)) (node (lf 34638441930803) (lf 1008923970718318638) (lf 7674737355146901635140) (lf 34638441930803)) (node (lf 1794139) (lf 1144040757645852756) (lf 1794139) (lf 1794139)) (node (lf 8523800631) (lf 6493947545257412608012) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093812749) (lf 8053702661) (lf 8560081968405024210970) (lf 4093812749)) (node (lf 12752191648) (lf 8855464075059188760628) (lf 12752191648) (lf 12752191648)) (node (lf 6510288929) (lf 124803965763596) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 5903633721598635327502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3424599) (lf 8117504219226196017166) (lf 106501)) (node (lf 3288670247) (lf 139646433427463) (lf 8560181053094384680996) (lf 3288670247)) (node (lf 100344827939109294114947084) (lf 1035930175722389562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 1022438072430329888) (lf 892971) (lf 892971))) (node (node (lf 918828891447050372) (lf 3539327) (lf 1044916484390223892) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 9372026947921477763116) (lf 855785090578890808) (lf 91277957943850287122169870)) (node (lf 981902380672499858) (lf 131948912214094) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919587536) (lf 1022438074980466758) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214797335) (lf 126452897726518) (lf 8560117995003019984918) (lf 2214797335)) (node (lf 11511308765289750265880) (lf 1144040757645852718) (lf 8560280156475442823248) (lf 11511308765289750265880)) (node (lf 51133398294605) (lf 1035945570093285462) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056379) (lf 7969714092754625363980) (lf 2056379) (lf 2056379))) (node (node (lf 4228128783) (lf 131950321729620) (lf 8117423161029972967450) (lf 4228128783)) (node (lf 97926681115941660810297348) (lf 1144016568389681206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 1022438071222370318) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 6789095451536813932558) (lf 3457325) (lf 3457325)))) (node (node (node (lf 139269) (lf 3514795) (lf 5903651739295679725588) (lf 139269)) (node (lf 12416589993) (lf 810742496564248620) (lf 936839987327369254) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 1008908579166224442) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 124805710315558) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 94566053412869) (lf 990873288190951444) (lf 3288473613)) (node (lf 132503030833297) (lf 131948911968302) (lf 891817184522125372) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 1035953265466703950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 5534662810227242549260) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 1008908580172857402) (lf 8560226081394077073430) (lf 12416458905)) (node (lf 1126004372998013082) (lf 837768492375031860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832845004) (lf 8855464099248444571744) (lf 14832845004) (lf 14832845004)) (node (lf 1040505) (lf 8560117989505461846028) (lf 1040505) (lf 1040505))) (node (node (lf 10551960982613441822734) (lf 1144031962157006934) (lf 6789149504627947126816) (lf 10551960982613441822734)) (node (lf 118210990497987) (lf 119852807913526) (lf 118210990497987) (lf 118210990497987)) (node (lf 8707908163813707907236) (lf 990873288526495764) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522869) (lf 720654012013346830) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253509) (lf 3441003) (lf 7231844334202947633172) (lf 1253509)) (node (lf 33538124898341) (lf 8264979109117012951084) (lf 7969822198936891752496) (lf 33538124898341)) (node (lf 1712209) (lf 1144026463994495052) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 1044959919931719728) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 125353251864622) (lf 7010483406417541988374) (lf 1204243)) (node (lf 31339638464533) (lf 112158239719470) (lf 1044949469739221052) (lf 31339638464533)) (node (lf 66526426882133) (lf 1026940568519524436) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 666609714691473420) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214813717) (lf 1035940073541779532) (lf 8117288053041151606810) (lf 2214813717)) (node (lf 69823216705591) (lf 98964100202548) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604047) (lf 1144040757646000230) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 8560226075896518934540) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1035953265466703877) (lf 990879885126238240) (lf 1351717)) (node (lf 5973352521) (lf 1026943867054456886) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 990874388038123542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 7010555459613533536270) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 7674701296663068655630) (lf 1597573)) (node (lf 56628540203047) (lf 1144040758115811430) (lf 792723700679311396) (lf 56628540203047)) (node (lf 13758980235) (lf 8855355991966666555450) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 137999044821018) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 828743699323617300) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 963864886311043116) (lf 8560280138883256778800) (lf 1062946280693907620)) (node (lf 1080987069898621072) (lf 8486529206778466173004) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139654084813030) (lf 1022431477373730878) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 98966248267908) (lf 1144013270325116980) (lf 792716001816215574) (lf 98966248267908)) (node (lf 34638307680295) (lf 1035947767908483118) (lf 8117540277710028996676) (lf 34638307680295)) (node (lf 12765561280206010400794) (lf 8855419057754612645974) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17114783975) (lf 7674539165976971395084) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164982626674442252) (lf 139647037456462) (lf 7969822186842263846938) (lf 10478164982626674442252)) (node (lf 1597507) (lf 9371981916323250487348) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 1130488178395004942) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440927) (lf 675618013457858574) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155205) (lf 3178841) (lf 990869989656068110) (lf 1155205)) (node (lf 3825541157) (lf 837764092583591980) (lf 8117360117232259432486) (lf 3825541157)) (node (lf 114912724082829) (lf 8265105217603160948794) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 1044959918857977888) (lf 811051) (lf 811051))) (node (node (lf 5301739535) (lf 94566925844524) (lf 7674728321559367811092) (lf 5301739535)) (node (lf 26941189365801) (lf 98961281417262) (lf 7674737348549831868472) (lf 26941189365801)) (node (lf 51133264076821) (lf 1008923970718318670) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367650955440) (lf 1022438075651555408) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410069) (lf 131950455947318) (lf 990874387568099350) (lf 3825410069)) (node (lf 101716906541208) (lf 837768490630168628) (lf 1044953867785846872) (lf 101716906541208)) (node (lf 6241869901) (lf 1144031961552978006) (lf 6241869901) (lf 6241869901)) (node (lf 892989) (lf 738667308729532428) (lf 892989) (lf 892989))) (node (node (lf 4228079639) (lf 9060679764) (lf 7969930273233320935450) (lf 4228079639)) (node (lf 918844288368394372) (lf 1026932871938015286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930430971973) (lf 1022399588717477908) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408175) (lf 7969687072256372719630) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204817) (lf 3424613) (lf 7010456383720266088468) (lf 204817)) (node (lf 1400875) (lf 8855247897879028072492) (lf 7674701309857208188966) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1026922977675739194) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 1022431475763118118) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 1144008872278605868) (lf 6789095455934860443670) (lf 5436219409)) (node (lf 1466419) (lf 102259816349742) (lf 104459913379900) (lf 1466419)) (node (lf 119311441748167) (lf 1144040757645852750) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 6789041407241773760524) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 102262634921989) (lf 990874387702579222) (lf 1269787)) (node (lf 4094124085) (lf 8486340042399976734772) (lf 4094124085) (lf 4094124085)) (node (lf 6510338135) (lf 1035951067651424352) (lf 6510338135) (lf 6510338135)) (node (lf 991345) (lf 972854491232043020) (lf 991345) (lf 991345))) (node (node (lf 794657) (lf 119855693889626) (lf 792721499374354464) (lf 794657)) (node (lf 1035937878814244998) (lf 131948912214070) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 1022401787874983958) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 7010501416418004992014) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384593) (lf 3285391) (lf 720657310548230164) (lf 1384593)) (node (lf 33538393350157) (lf 837764096744439852) (lf 891809487940714544) (lf 33538393350157)) (node (lf 62127843434513) (lf 1026932871938080844) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 1022425979412856888) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 131950455947310) (lf 8117288050842128351254) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 119852807864366) (lf 120952588042300) (lf 93091568025196665124454420)) (node (lf 66526963769417) (lf 1144034160575987796) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852564565) (lf 7969660049559096819724) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812111373) (lf 112158239719429) (lf 738675007592628250) (lf 1812111373)) (node (lf 4228309039) (lf 1008905279020630068) (lf 4228309039) (lf 4228309039)) (node (lf 6510338137) (lf 1022399588180606988) (lf 6510338137) (lf 6510338137)) (node (lf 3326217) (lf 5682263785514463297550) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 1080989262411497479) (lf 855771896439357472) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1144037459110920246) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 137998776385558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 8560081961807954444302) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 8560145012202737745934) (lf 1597575)) (node (lf 127004935774371) (lf 131949449314311) (lf 7969822192339821985828) (lf 127004935774371)) (node (lf 1679437) (lf 1008908577555464250) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 1022413883174158368) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5167521805) (lf 3473789) (lf 828743701605318676) (lf 5167521805)) (node (lf 1062946280693858444) (lf 1008900882584829996) (lf 936849882932019256) (lf 1062946280693858444)) (node (lf 5704933443) (lf 1035940072535146572) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 1022425980218163268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838921751) (lf 112159246352438) (lf 792716004097916950) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 1080987063388209198) (lf 8117504250012521594950) (lf 93696104730989123407855654)) (node (lf 1126020867820241098) (lf 8486511197877514797142) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8121147497) (lf 8559982881516640485388) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998020239884300) (lf 123154228576340) (lf 855768595756974106) (lf 10478164998020239884300)) (node (lf 14161584323) (lf 918836583665713206) (lf 14161584323) (lf 14161584323)) (node (lf 1013430876934635680) (lf 1022413881966198798) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195173) (lf 7674521152677973508110) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3359067) (lf 5903633724897170210836) (lf 122887)) (node (lf 7046897705) (lf 963864884029014060) (lf 7010591501604692099110) (lf 7046897705)) (node (lf 130306155323589) (lf 9371909862027747311674) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941731) (lf 1022421580024102948) (lf 1941731) (lf 1941731))) (node (node (lf 9664848006) (lf 94567060324396) (lf 7969885233938512265236) (lf 9664848006)) (node (lf 11215841098488869093392) (lf 98964099989550) (lf 8560226100085774745656) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 1008926169741606990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 1022438076188426328) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 9060679734) (lf 8117423158830949711894) (lf 5973155865)) (node (lf 11584834534455803985946) (lf 963869282075590708) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 794717) (lf 9371972930014716657754) (lf 794717) (lf 794717)) (node (lf 8523604031) (lf 792710504258076684) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858203) (lf 1008923973335646294) (lf 8117540254620284813338) (lf 6375858203)) (node (lf 1026932878649892996) (lf 1144026463994478646) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1022408384810631188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 6493974567954688507918) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598041) (lf 3359079) (lf 8117261028144852451348) (lf 598041)) (node (lf 3154468875) (lf 918828887084285996) (lf 8560145025396877279270) (lf 3154468875)) (node (lf 44535523106831) (lf 9371981919621785370682) (lf 44535523106831) (lf 44535523106831)) (node (lf 925805) (lf 1044959919260631078) (lf 925805) (lf 925805))) (node (node (lf 14026940559) (lf 9060139054) (lf 7969687076654419230742) (lf 14026940559)) (node (lf 12550840499) (lf 1026922976333217838) (lf 990899676335603772) (lf 12550840499)) (node (lf 1108004270019068102) (lf 981902372551442516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1859795) (lf 7674485122781442850828) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 1144016568860000314) (lf 6493974574551758274586) (lf 6107389979)) (node (lf 499771) (lf 8265060178308352278580) (lf 499771) (lf 499771)) (node (lf 69825364451415) (lf 1144037459111116896) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 7969849200743446724620) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 828750296393383968) (lf 2617548835)) (node (lf 1646665) (lf 1026938369496236086) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 1022413882503069718) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309881) (lf 6789149494732342476814) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646761) (lf 3424627) (lf 7010501419716539875348) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 9371864818334892130348) (lf 96763331969072) (lf 90673421184014633310388236)) (node (lf 101553901350691461164236816) (lf 1144026463994544204) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523751535) (lf 1022438074040942648) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 139646903238702) (lf 738672806287671318) (lf 14161207443)) (node (lf 134702591025301) (lf 139646433083438) (lf 7674737351848366751806) (lf 134702591025301)) (node (lf 123709622509769) (lf 123153356161108) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443539636) (lf 5682272791614206427148) (lf 16443539636) (lf 16443539636))) (node (node (lf 6241345549) (lf 1144026464598868044) (lf 747682206847385626) (lf 6241345549)) (node (lf 17114325179) (lf 1144013269855010868) (lf 17114325179) (lf 17114325179)) (node (lf 53332555800657) (lf 1022413881831981068) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195157) (lf 666610814203101198) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565667) (lf 125353386246244) (lf 891800693458386976) (lf 125905692565667)) (node (lf 14564270277) (lf 1144039658134208566) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 1022408385213284378) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227975) (lf 7674674275065304383502) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286727) (lf 3457357) (lf 936826793187835918) (lf 286727)) (node (lf 125906229502117) (lf 1080990361923141637) (lf 8117540257918819696672) (lf 125906229502117)) (node (lf 8560262142083443769540) (lf 1144046255204073526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 855768598240018458) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3375481) (lf 747678906030800916) (lf 11476770955)) (node (lf 97318390292621) (lf 1008900880974118956) (lf 7674737344151785357360) (lf 97318390292621)) (node (lf 132505178579089) (lf 9371909871923351961676) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927727) (lf 124808529051708) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704458261) (lf 963869285229969460) (lf 747680005542428694) (lf 5704458261)) (node (lf 9002839869819446395028) (lf 8053751854) (lf 990896377935134782) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1144039658134208596) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147447) (lf 8117243009348296425484) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093911053) (lf 126452897726542) (lf 7674638252865355120666) (lf 4093911053)) (node (lf 12416589985) (lf 1008905280631341108) (lf 12416589985) (lf 12416589985)) (node (lf 6510321697) (lf 1022431474018287628) (lf 6510321697) (lf 6510321697)) (node (lf 3277079) (lf 666610816484802574) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490133) (lf 882783598598979598) (lf 1597587)) (node (lf 126455045701766) (lf 1144046255808168048) (lf 90166262202404) (lf 126455045701766)) (node (lf 100344827939109294114947140) (lf 963872580610719802) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 1022425977802244128) (lf 909421) (lf 909421))) (node (node (lf 774698310208405636) (lf 3408255) (lf 972858889278554132) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 1035922480349102124) (lf 7674701319752812838968) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 117653516222542) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 1044959921273897028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117657878806662) (lf 119855827861558) (lf 7969822184643240591382) (lf 117657878806662)) (node (lf 66524279136309) (lf 1144039658134208558) (lf 1044943972181196870) (lf 66524279136309)) (node (lf 1810525) (lf 1026938370838528086) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 7010483400919983849484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214780943) (lf 126450682986501) (lf 1044919782925107226) (lf 2214780943)) (node (lf 55531042086981) (lf 1035930175722176566) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 5903651735997144842254) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3539291) (lf 7674521155976508391444) (lf 1237127)) (node (lf 11879653541) (lf 810742494550982700) (lf 8560118003799113007142) (lf 11879653541)) (node (lf 121509793800333) (lf 8412724206189379584058) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056431) (lf 1044959919126413348) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 1035922479140667397) (lf 936830092662407188) (lf 3288473615)) (node (lf 132503030833321) (lf 117653515976750) (lf 8560280143281303289912) (lf 132503030833321)) (node (lf 52232775720983) (lf 1080987063388209230) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 1044959922884509788) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 963872583899070522) (lf 891795195900248086) (lf 10805780629)) (node (lf 102816351084699) (lf 98964100005940) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977997) (lf 9372026973210245202010) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204511772862) (lf 7231952416195958210572) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10551960982613844508694) (lf 1080981567373705302) (lf 1044919782925385754) (lf 10551960982613844508694)) (node (lf 98530627489893313900199942) (lf 8053702710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 1022424877485293588) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375413) (lf 7674566188674247294990) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3309929) (lf 6789122476433113088020) (lf 1384583)) (node (lf 12550758539) (lf 1080958476085542956) (lf 8560280133385698639910) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 1026932871938031692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893005) (lf 1022431476434206768) (lf 893005) (lf 893005))) (node (node (lf 14027071633) (lf 8926167086) (lf 6493974572352735019030) (lf 14027071633)) (node (lf 1482805) (lf 112155823800366) (lf 972891874627551292) (lf 1482805)) (node (lf 1108003719927611542) (lf 117655797940308) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991349) (lf 6124985642184786214924) (lf 991349) (lf 991349))) (node (node (lf 119859250946194) (lf 981896878013235276) (lf 7305631313796454940698) (lf 119859250946194)) (node (lf 1564735) (lf 963869282075787316) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1144039658134372452) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 123154362990688) (lf 882793492458733600) (lf 11476983971)) (node (lf 5436416069) (lf 1080983764853276726) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022425977131155478) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 8117315068041846112270) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1044913185855340558) (lf 1138821)) (node (lf 8412526040113556504708) (lf 126452763656294) (lf 747687702123823140) (lf 8412526040113556504708)) (node (lf 6107553867) (lf 7896125300132025040954) (lf 6107553867) (lf 6107553867)) (node (lf 128108608659657) (lf 1130522264061280282) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13624270987) (lf 3473785) (lf 792714902304587796) (lf 13624270987)) (node (lf 130304007577741) (lf 1144008871808499756) (lf 8560226095687728234544) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 9371927886321861476428) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175194343) (lf 15234482236) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572884127876) (lf 98964099989509) (lf 8117315072439892623382) (lf 83572884127876)) (node (lf 34638441930791) (lf 1080981565829988398) (lf 891820484667686980) (lf 34638441930791)) (node (lf 12765570287955625001034) (lf 131949449314388) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7986798679) (lf 6789095450437302304780) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241296397) (lf 8926462030) (lf 828746997858500634) (lf 6241296397)) (node (lf 12752126112) (lf 1026919679140855860) (lf 12752126112) (lf 12752126112)) (node (lf 6510223393) (lf 1044959917515800588) (lf 6510223393) (lf 6510223393)) (node (lf 3522845) (lf 6124994650483552600078) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3473751) (lf 936826794127523854) (lf 172037)) (node (lf 3825541159) (lf 139647037456504) (lf 990882084283973668) (lf 3825541159)) (node (lf 100344827939107644646129676) (lf 1080966172667183162) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909387) (lf 1130524463487221792) (lf 909387) (lf 909387))) (node (node (lf 918828891648401540) (lf 3244417) (lf 7969849205141493235732) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 1144008871808794668) (lf 8560145035292481929272) (lf 91277957943850287122137102)) (node (lf 48933972369429) (lf 8053751886) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587504) (lf 124807858077766) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410071) (lf 131948911968261) (lf 855766396733718550) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 131949449314350) (lf 1044949469739335760) (lf 11511308765289616048152)) (node (lf 6241869909) (lf 9371981935014948159574) (lf 6241869909) (lf 6241869909)) (node (lf 958557) (lf 8117288045344570212364) (lf 958557) (lf 958557))) (node (node (lf 6375612431) (lf 131950455947348) (lf 855768597904474138) (lf 6375612431)) (node (lf 97926681115943860034904068) (lf 112155823800374) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859779) (lf 1130524462279262222) (lf 1859779) (lf 1859779)) (node (lf 3506477) (lf 693632411967373326) (lf 3506477) (lf 3506477)))) (node (node (node (lf 204805) (lf 3539297) (lf 6493947549655459119124) (lf 204805)) (node (lf 15637815465) (lf 7896017206044386557996) (lf 972868784883204134) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 9371954898024021098554) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 1022421580158320678) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 94566926450732) (lf 8560280123490093989908) (lf 5435957261)) (node (lf 16174686377) (lf 8053506094) (lf 936853181466918972) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 125352379449422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 5903597691702104670220) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1026922978548154426) (lf 8117540252421261557782) (lf 14563942553)) (node (lf 1126002723126591642) (lf 7896044232040197341236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15034196172) (lf 1026943868396666976) (lf 15034196172) (lf 15034196172)) (node (lf 1040497) (lf 855760899175579660) (lf 1040497) (lf 1040497))) (node (node (lf 1318945) (lf 1035947770123173978) (lf 747685503100567584) (lf 1318945)) (node (lf 127008023060679) (lf 123151745450038) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 1022438071625023508) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359031) (lf 8560009904213916385294) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384581) (lf 3457387) (lf 7674566191972782178324) (lf 1384581)) (node (lf 24741897609229) (lf 8412553061706957799468) (lf 8560118009296671146032) (lf 24741897609229)) (node (lf 53331750412365) (lf 963882476215369804) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 124806918275128) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 126450682675205) (lf 7231844335302459260950) (lf 1543675923)) (node (lf 33538661720085) (lf 1144026463994478638) (lf 990910671452045372) (lf 33538661720085)) (node (lf 48934106603545) (lf 1035947767908483156) (lf 48934106603545) (lf 48934106603545)) (node (lf 958565) (lf 7010429357724455305228) (lf 958565) (lf 958565))) (node (node (lf 2214813709) (lf 1080976069681348684) (lf 720660609083113498) (lf 2214813709)) (node (lf 4228341807) (lf 1144013269854961716) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 1144046255204139120) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 972854491634925580) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 1035953267547095140) (lf 87967238946848) (lf 55528894275619)) (node (lf 7047094345) (lf 1035951066443415606) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 1022438071759241238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 7674638246268285353998) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 7969849201842958352398) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1144040758250029158) (lf 828752495416639524) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 918836586618650682) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 1044959918455324698) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3391869) (lf 7010591491709087449108) (lf 1155085)) (node (lf 8707655931444491223180) (lf 9371909854331165917228) (lf 1044931877553291312) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1026932873280389196) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1022435875420307518) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 102263507337270) (lf 7010555464011580047382) (lf 1237015)) (node (lf 30239992635415) (lf 1080983764853276718) (lf 972885277960503364) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 981902374564741206) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17114783959) (lf 7969687071156861091852) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164998020239933460) (lf 117656670355540) (lf 8117396139432208695322) (lf 10478164998020239933460)) (node (lf 4765294659) (lf 1080962874669400116) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 1022405085873045518) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473695) (lf 7010438366023221690382) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3211609) (lf 8560280120191559106574) (lf 1220741)) (node (lf 7046766629) (lf 918828887084220460) (lf 792724800190939174) (lf 7046766629)) (node (lf 112713566560397) (lf 8486466146488078221370) (lf 112713566560397) (lf 112713566560397)) (node (lf 614443) (lf 1022408385884373028) (lf 614443) (lf 614443))) (node (node (lf 5301985295) (lf 810742499852582956) (lf 8117450179329202356244) (lf 5301985295)) (node (lf 62125695688749) (lf 98961684070446) (lf 7969885253729721565240) (lf 62125695688749)) (node (lf 48933972254741) (lf 1080981565829988430) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 124808529166416) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972893717) (lf 8053506053) (lf 82469680807958) (lf 5972893717)) (node (lf 1531963) (lf 918833285130797108) (lf 1044956066809102428) (lf 1531963)) (node (lf 761947) (lf 1008926171352268890) (lf 761947) (lf 761947)) (node (lf 761917) (lf 7674584201973245181964) (lf 761917) (lf 761917))) (node (node (lf 6375563287) (lf 139646903238740) (lf 8117504225823265783834) (lf 6375563287)) (node (lf 8412634141899923931268) (lf 1035940071326974006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1022401787740766228) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 8117261024846317568014) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335889) (lf 3457381) (lf 7231817312605183361044) (lf 335889)) (node (lf 3154485291) (lf 810742498980167724) (lf 7969849215037097885734) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 9371972912422530613306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 1022435873809694758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 1144008872412823596) (lf 693636810013884438) (lf 9731956877)) (node (lf 3691421747) (lf 963872580610506798) (lf 1044939574134423612) (lf 3691421747)) (node (lf 135804250415303) (lf 131949449314382) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 639588116927201292) (lf 2023635) (lf 2023635))) (node (node (lf 483355) (lf 102263507845178) (lf 8560280124589605617686) (lf 483355)) (node (lf 4094124085) (lf 8855274923874838855732) (lf 4094124085) (lf 4094124085)) (node (lf 6510338127) (lf 9371981940512506298464) (lf 6510338127) (lf 6510338127)) (node (lf 991329) (lf 990868890009960460) (lf 991329) (lf 991329))) (node (node (lf 15100813465) (lf 1144034161046044762) (lf 7674638256163890004000) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 8053751862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1022405086409916438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 7674584203072756809742) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646737) (lf 3482023) (lf 8560009907512451268628) (lf 1646737)) (node (lf 33538124849165) (lf 9371783753541599313964) (lf 936845484885508144) (lf 33538124849165)) (node (lf 101553310987325458780586000) (lf 1035940071327039564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 1022431476971077688) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 8053440517) (lf 720658410059857942) (lf 14161191059)) (node (lf 101716973740197) (lf 123151745400878) (lf 1044956066809086012) (lf 101716973740197)) (node (lf 103971162662587912732344344) (lf 1026943867054456916) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564533) (lf 8117234002149041668108) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093861909) (lf 112159112495180) (lf 6494001596149522546714) (lf 4093861909)) (node (lf 69823216672815) (lf 1035926877187506228) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 1022401787203895308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 5903624714399380570126) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552483) (lf 1080989263955099748) (lf 7674728328156437577760) (lf 95119098552483)) (node (lf 14564270279) (lf 1035953265466703926) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1044959918186889238) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 828740400788733966) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 7305793436785970806798) (lf 1204363)) (node (lf 92370185240710) (lf 131950456012912) (lf 8117396144929766834212) (lf 92370185240710)) (node (lf 51132727140421) (lf 1035930175722340410) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 1022418281220735008) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167751181) (lf 3506557) (lf 8560117993903508357140) (lf 5167751181)) (node (lf 34637904994343) (lf 9371954890327439704108) (lf 972878680487854136) (lf 34637904994343)) (node (lf 5704933395) (lf 9371981929517390020684) (lf 5704933395) (lf 5704933395)) (node (lf 7583965233) (lf 1022431477776384068) (lf 7583965233) (lf 7583965233))) (node (node (lf 84023517546404981246148614) (lf 9060335670) (lf 8560081966206000955414) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 123153356161070) (lf 8560226107782356140102) (lf 93696104730989123407855638)) (node (lf 1126020867820241050) (lf 8855446079352376918102) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8121032793) (lf 6125039685380314759180) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214813719) (lf 123151745449991) (lf 936833390257602586) (lf 2214813719)) (node (lf 13624729795) (lf 102259816349750) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844512) (lf 1022418280012775438) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227941) (lf 7969669057857863204878) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3391835) (lf 6124994653782087483412) (lf 188423)) (node (lf 11342766245) (lf 981879282806931500) (lf 7674674288259443916838) (lf 11342766245)) (node (lf 114912724033677) (lf 8265123232001670463546) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 1022424878559035428) (lf 2056429) (lf 2056429))) (node (node (lf 9597698182) (lf 963864887317676076) (lf 891794096388620308) (lf 9597698182)) (node (lf 11216124826914795126800) (lf 1144013269854748718) (lf 8117540271112959230008) (lf 11216124826914795126800)) (node (lf 102762974726246480931749908) (lf 1035947767908483150) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 124809066037336) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 139646903238710) (lf 855766398881218582) (lf 10268893333)) (node (lf 11584825526706189451290) (lf 981883680853508148) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241820749) (lf 8855473103149164445786) (lf 6241820749) (lf 6241820749)) (node (lf 14093884494345342271550) (lf 7674638245168773726220) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4228046863) (lf 1026938371845161046) (lf 972862188216320026) (lf 4228046863)) (node (lf 1630279) (lf 117653516173366) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1022413882368851988) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211569) (lf 6789122473134578204686) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598057) (lf 3408231) (lf 693635712783958036) (lf 598057)) (node (lf 11611234467) (lf 94563637575724) (lf 936839988267057190) (lf 11611234467)) (node (lf 52232238784527) (lf 1080966173204283450) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 1022418282294476848) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 102263507337262) (lf 8117261029244364079126) (lf 10805715085)) (node (lf 12148170915) (lf 1035930175722176558) (lf 107758448312380) (lf 12148170915)) (node (lf 972895731106496662) (lf 1008923970718318676) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1859763) (lf 8117206980551277395980) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 1144016568994218042) (lf 6789122479731647971354) (lf 120409073868947)) (node (lf 4094074925) (lf 8855355988668131672116) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 1035953266674679908) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 8117423153333391573004) (lf 3416479) (lf 3416479))) (node (node (lf 3422855203) (lf 1080987064797626464) (lf 7231952427191074488352) (lf 3422855203)) (node (lf 4899528773) (lf 1080981565829988406) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1022418280549646358) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326265) (lf 747675607495917582) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7379454317793767374980) (lf 3473779) (lf 7674584206371291693076) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 963864884029276204) (lf 1044931877553012784) (lf 90673421238059478307651596)) (node (lf 123709085556937) (lf 8043744298613848326220) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 1044959920468590648) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 139647037456430) (lf 8117306065240637866006) (lf 12013756563)) (node (lf 134702322458773) (lf 117653516222510) (lf 891817186132803646) (lf 134702322458773)) (node (lf 123709622509721) (lf 1144037459110920276) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023543) (lf 5903633720499123699724) (lf 2023543) (lf 2023543))) (node (node (lf 6241624091) (lf 117656804573262) (lf 8560036932408750424090) (lf 6241624091)) (node (lf 17047216314) (lf 963869284357554228) (lf 17047216314) (lf 17047216314)) (node (lf 6510321753) (lf 1022418279878557708) (lf 6510321753) (lf 6510321753)) (node (lf 3277077) (lf 7010429358823966933006) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436579) (lf 1144039658134208517) (lf 7969930276531855818784) (lf 125906229436579)) (node (lf 15638012101) (lf 1080990361923141686) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 1022413882771505178) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260743) (lf 828740403070435342) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548875) (lf 3490125) (lf 972855590743670798) (lf 548875)) (node (lf 6641602578041397330052) (lf 1080990363332509798) (lf 972865486751203360) (lf 6641602578041397330052)) (node (lf 1663051) (lf 139646433427510) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1130507970409906202) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 3408249) (lf 7010510426915794632724) (lf 13624254603)) (node (lf 95119232770189) (lf 1026915279752036396) (lf 8560181059691454447664) (lf 95119232770189)) (node (lf 132506252353737) (lf 8265123241897275113548) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735119) (lf 124809065988156) (lf 8523735119) (lf 8523735119))) (node (node (lf 5704687637) (lf 1035926877187244037) (lf 7010510428015306260502) (lf 5704687637)) (node (lf 1098977826827436180) (lf 139646433132590) (lf 8560280146579838173246) (lf 1098977826827436180)) (node (lf 1008925627905540248) (lf 1080990361923141716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800679) (lf 675616916227932172) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241394701) (lf 131950321729614) (lf 8117360110635189665818) (lf 6241394701)) (node (lf 104465954111648) (lf 9371954894725486215220) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510288977) (lf 1022435872064864268) (lf 6510288977) (lf 6510288977)) (node (lf 3375389) (lf 8559955861018387841038) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3359063) (lf 8117459183229922230286) (lf 1597603)) (node (lf 1384489) (lf 139646433427461) (lf 1044925280483246116) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 981886979388637242) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893027) (lf 1022431475360464928) (lf 893027) (lf 893027))) (node (node (lf 918813498284261508) (lf 3473791) (lf 990873288056471572) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 9371981911925203976236) (lf 7969849224932702535736) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 119852807913550) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 1022431477910601798) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 125353251864630) (lf 8117396137233185439766) (lf 1253401)) (node (lf 11511025036863824265240) (lf 1080990361923141678) (lf 972891875030270032) (lf 11511025036863824265240)) (node (lf 53332555817045) (lf 9371972927815693402198) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 7231844329804901122060) (lf 2089211) (lf 2089211))) (node (node (lf 4228128791) (lf 126452763508820) (lf 7674701303260138422298) (lf 4228128791)) (node (lf 97926090784102505085681668) (lf 1080966172666970166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 6125012664882062114830) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3318163) (lf 8117243013746342936596) (lf 1368199)) (node (lf 12416524453) (lf 6862999537914772619308) (lf 855775192826740774) (lf 12416524453)) (node (lf 130305886822541) (lf 8486511182484352008250) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 1022413883576811558) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 1035922481355735084) (lf 8560226080294565445652) (lf 5435957263)) (node (lf 11879686289) (lf 123151745204270) (lf 1044936275599802424) (lf 11879686289)) (node (lf 48934106488855) (lf 123153356161102) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 127558583386206) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12416393365) (lf 981886982408585274) (lf 8117504223624242528278) (lf 12416393365)) (node (lf 1126004372998078634) (lf 1144013269854765108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15034196186) (lf 1144034160576233562) (lf 15034196186) (lf 15034196186)) (node (lf 140204511707326) (lf 7305739392490930634764) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10551960982613844508686) (lf 117655797940229) (lf 738678303845810208) (lf 10551960982613844508686)) (node (lf 98531217785703672605851654) (lf 139646433083446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1022425976996937748) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 7969714093854136991758) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646727) (lf 3359083) (lf 720657308266528788) (lf 1646727)) (node (lf 837764100167843978) (lf 94566053494828) (lf 828759092486406192) (lf 837764100167843978)) (node (lf 100949364644900102929432590) (lf 1080976068271784012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 892973) (lf 1022435874480783408) (lf 892973) (lf 892973))) (node (node (lf 14027202705) (lf 117656804573230) (lf 6789122477532624715798) (lf 14027202705)) (node (lf 33538930286629) (lf 963882476215304238) (lf 990906273405468732) (lf 33538930286629)) (node (lf 1777753) (lf 1144031961552699476) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 6493920523659648335884) (lf 8121131109) (lf 8121131109))) (node (node (lf 119859250946186) (lf 1026932871938015239) (lf 7674566195271317061658) (lf 119859250946186)) (node (lf 34638576148527) (lf 981883680853704756) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376054863) (lf 1080990362460094566) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 8117504218126684389388) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1144037459580928096) (lf 936836688792485920) (lf 12013854883)) (node (lf 5973286981) (lf 119854821228598) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1022431474689376278) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506491) (lf 747675609777618958) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 7231979438893234110478) (lf 1204357)) (node (lf 8412526040113757855876) (lf 126452897874022) (lf 6789194542823244169252) (lf 8412526040113757855876)) (node (lf 13758980291) (lf 8265060181606887161914) (lf 13758980291) (lf 13758980291)) (node (lf 128108608659625) (lf 1022438072027676698) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476885643) (lf 3187075) (lf 7674638249566820237332) (lf 11476885643)) (node (lf 130303739076749) (lf 8043744281021662281772) (lf 8560262124484747264048) (lf 130303739076749)) (node (lf 1080978823225868432) (lf 1008918474770874444) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114734831) (lf 127558583386172) (lf 17114734831) (lf 17114734831))) (node (node (lf 810731505810817156) (lf 98964972961844) (lf 747680007824130070) (lf 810731505810817156)) (node (lf 34638441930775) (lf 117655797940270) (lf 7969930296323065118788) (lf 34638441930775)) (node (lf 12765570287955625000986) (lf 1144046255204073556) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 7986798647) (lf 693631312455745548) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241624085) (lf 9060679758) (lf 7231952423892539605018) (lf 6241624085)) (node (lf 104465954111648) (lf 9371972909123995729972) (lf 104465954111648) (lf 104465954111648)) (node (lf 106389051217826615441096736) (lf 675618016075104270) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359007) (lf 6493929531958414721038) (lf 3359007) (lf 3359007)))) (node (node (node (lf 303109) (lf 3490135) (lf 8560226076996030562318) (lf 303109)) (node (lf 7046766631) (lf 810742494416715820) (lf 792724797909237798) (lf 7046766631)) (node (lf 100344827939109294114897932) (lf 102262635135034) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909355) (lf 124805307940896) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 3277185) (lf 8117423157731438084116) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 98959670804526) (lf 7969876246530466807864) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 139646433132622) (lf 46734814781461) (lf 46734814781461)) (node (lf 8892402629997261095088) (lf 1044959921408114758) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893719) (lf 131950321729590) (lf 891795194289553430) (lf 5972893719)) (node (lf 12416622761) (lf 1144046255204073518) (lf 990910671586295896) (lf 12416622761)) (node (lf 6241869909) (lf 1080981566367072342) (lf 6241869909) (lf 6241869909)) (node (lf 958525) (lf 720652912501719052) (lf 958525) (lf 958525))) (node (node (lf 6375858209) (lf 8053751813) (lf 8560145018799807512602) (lf 6375858209)) (node (lf 125907840311491) (lf 963882476215304246) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 124804099981326) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 7010456380421731205134) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335877) (lf 3375461) (lf 6789095454835348815892) (lf 335877)) (node (lf 15637881001) (lf 8043591158634331406380) (lf 990883183661121574) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 8486529196882861523002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 1022424878693253158) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 94566053412871) (lf 5903651740395191353366) (lf 3288604689)) (node (lf 16174686353) (lf 139646432886830) (lf 972881979022753852) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 1144039658134208590) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007251) (lf 6051171644292049518604) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1080966174076698682) (lf 972859989193064470) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 8043618184630142189620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 9371972933313251541088) (lf 53332690034767) (lf 53332690034767)) (node (lf 1040481) (lf 882782497342455820) (lf 1040481) (lf 1040481))) (node (node (lf 270361) (lf 1080983766262743130) (lf 747685505382268960) (lf 270361)) (node (lf 127008023044291) (lf 125351037141046) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 124804502634516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 6493992582353198022670) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646725) (lf 3506539) (lf 7969714097152671875092) (lf 1646725)) (node (lf 33538393350181) (lf 8486340038001930223660) (lf 855780690384879664) (lf 33538393350181)) (node (lf 62127843434573) (lf 981896874993287244) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177901) (lf 1022421581366280248) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 126452897726510) (lf 7674566193072293806102) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 5637783598) (lf 118753564753980) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 1080983764853276756) (lf 66526963769431) (lf 66526963769431)) (node (lf 958549) (lf 7231790286609372577804) (lf 958549) (lf 958549))) (node (node (lf 4093911067) (lf 1080976068271767559) (lf 8560009910810986151962) (lf 4093911067)) (node (lf 69823216705583) (lf 963869282075836468) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338141) (lf 1022395190134030348) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 990868890144440332) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 1035953267681312868) (lf 1044923081459990560) (lf 55528894341157)) (node (lf 7047159881) (lf 1080987063388209206) (lf 7047159881) (lf 7047159881)) (node (lf 8781695141208057757862) (lf 1130524462816133142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178821) (lf 8117360104038119899150) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 8117423154432903200782) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 131949449314309) (lf 7010591500505180471332) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 9371864826031473524794) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 1022407286104293408) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5167489035) (lf 3416479) (lf 7674674278363839266836) (lf 5167489035)) (node (lf 1062946280693907596) (lf 981879284820557868) (lf 855785088431390776) (lf 1062946280693907596)) (node (lf 5839167571) (lf 9371972922318135263308) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 138001460740158) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838675991) (lf 102263641554998) (lf 7674638250666331865110) (lf 5838675991)) (node (lf 34638307581975) (lf 119854821228590) (lf 990899676470018116) (lf 34638307581975)) (node (lf 121510733439131) (lf 9371927891819419615318) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 8117261023746805940236) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020239933452) (lf 117656804573268) (lf 828747000140202010) (lf 10478164998020239933452)) (node (lf 13356277955) (lf 9372026952319524274228) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1022407284896333838) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490079) (lf 7231799294908138962958) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3277145) (lf 1044913185855619086) (lf 1351813)) (node (lf 3825606697) (lf 94563234857004) (lf 8560081975002093977638) (lf 3825606697)) (node (lf 121509793849485) (lf 8855401027962940342330) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355938164704931299370) (lf 1022418281489170468) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 79174434898054) (lf 918828887084204039) (lf 882786897133862932) (lf 79174434898054)) (node (lf 62125695688745) (lf 1008905279020367918) (lf 891813887597920312) (lf 62125695688745)) (node (lf 51132995510293) (lf 117655797940302) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 1044959922079203408) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 8926462006) (lf 7674701301061115166742) (lf 3825475609)) (node (lf 11584834534455804051498) (lf 98961281433652) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510321749) (lf 9371954915616207143002) (lf 6510321749) (lf 6510321749)) (node (lf 1711431637323710524) (lf 738667311011233804) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 4228079631) (lf 139647037456468) (lf 936833391197290522) (lf 4228079631)) (node (lf 1026930679425286276) (lf 1080976068271767606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 1022405086275698708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 693632414249074702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598033) (lf 3506533) (lf 7674539170375017906196) (lf 598033)) (node (lf 3959791659) (lf 9371756731943835041836) (lf 8117423167627042734118) (lf 3959791659)) (node (lf 44535523139655) (lf 8855473085556978401338) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 1022438072832983078) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 98964972404782) (lf 7010456384819777716246) (lf 10805715087)) (node (lf 3959857203) (lf 981886979388424238) (lf 936856480001851452) (lf 3959857203)) (node (lf 119311441649815) (lf 1144046255204073550) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 7010402336126691033100) (lf 2023603) (lf 2023603))) (node (node (lf 745499) (lf 102262634921991) (lf 1044917583902130198) (lf 745499)) (node (lf 4094124077) (lf 837768494790950964) (lf 4094124077) (lf 4094124077)) (node (lf 8523620447) (lf 1080987063925211232) (lf 8523620447) (lf 8523620447)) (node (lf 925793) (lf 76972122669068) (lf 925793) (lf 925793))) (node (node (lf 15100813457) (lf 1144034161180262490) (lf 792721501656055840) (lf 15100813457)) (node (lf 1035945575462789254) (lf 139646433132598) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563847118798886) (lf 1022407285433204758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 738668410522861582) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384601) (lf 3359091) (lf 6493992585651732906004) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 8043699245025388494892) (lf 972874282441343024) (lf 90671650296583557193433100)) (node (lf 101553901283135817486237712) (lf 1080976068271833164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 1022435875017654328) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 8926461998) (lf 8560009908611962896406) (lf 10403111059)) (node (lf 101716973625493) (lf 131948912164910) (lf 127550328913980) (lf 101716973625493)) (node (lf 103972048106303450790821912) (lf 1035951066443415636) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852433461) (lf 666609716973174796) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241345557) (lf 112159246712908) (lf 6789149501329412243482) (lf 6241345557)) (node (lf 8523341879) (lf 1080962874132299828) (lf 8523341879) (lf 8523341879)) (node (lf 6510338129) (lf 1022405085738827788) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 6124985643284297842702) (lf 3244301) (lf 3244301))) (node (node (lf 125905424130211) (lf 125352379449349) (lf 7969876233336327274528) (lf 125905424130211)) (node (lf 15638012103) (lf 1080989262411497526) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1022405086678351898) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 7010591488410552565774) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 7674728318260832927758) (lf 1335435)) (node (lf 1035920284480454790) (lf 1144046255204073477) (lf 855774093315112996) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 1080966172667134010) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 124805307662368) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 855765297222090772) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 8855464070661142249516) (lf 990893079265771576) (lf 26941189316623)) (node (lf 6107619411) (lf 1080976068808933452) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 1022435875822960708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83573018345606) (lf 8926167094) (lf 828744798835245078) (lf 83573018345606)) (node (lf 93696104730989123407757334) (lf 1144037459110920238) (lf 972886377472131142) (lf 93696104730989123407757334)) (node (lf 1126020867820175514) (lf 9371954913417183887446) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8121032761) (lf 6493974566855176880140) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214813711) (lf 123154362794068) (lf 972862187813437466) (lf 2214813711)) (node (lf 14161600707) (lf 963872580610506806) (lf 14161600707) (lf 14161600707)) (node (lf 123709823778976) (lf 124804099702798) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260709) (lf 8117243010447808053262) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3440987) (lf 6789077440436839301140) (lf 319495)) (node (lf 11879653543) (lf 1080958476085477420) (lf 7969822193439333613606) (lf 11879653543)) (node (lf 130306960662733) (lf 8855419042361449857082) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 1022425978070679588) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 981879285827190828) (lf 8560181044298291658772) (lf 1187857)) (node (lf 11216124826914795094032) (lf 102258474139694) (lf 972878680890736696) (lf 11216124826914795094032)) (node (lf 102762974726248130400518164) (lf 1080983764853276750) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 1044959922616074328) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 139646432886791) (lf 8560145016600784257046) (lf 10805780631)) (node (lf 11584834533905444192282) (lf 1008905279020384308) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241820749) (lf 1035947769116541018) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 792710506539778060) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375530511) (lf 1035945568885194757) (lf 8560262112390119358490) (lf 6375530511)) (node (lf 56630687899719) (lf 123151745400886) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 1022418280415428628) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244337) (lf 720654009731645454) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 8559982885914686996500) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 981879282806997036) (lf 8560226090190170095654) (lf 12550774955)) (node (lf 43435743043599) (lf 9372026955618059157562) (lf 43435743043599) (lf 43435743043599)) (node (lf 893029) (lf 124806381404208) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 102263641554990) (lf 693636812295585814) (lf 11879456909)) (node (lf 12148170899) (lf 1080966172666970158) (lf 972886377069330492) (lf 12148170899)) (node (lf 1108004270019068054) (lf 1026938369496236116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1728691) (lf 639588119208902668) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868939) (lf 112159246368844) (lf 720660606801412122) (lf 120409073868939)) (node (lf 4094074925) (lf 918833288083767348) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451407) (lf 9371981942711529554020) (lf 69825364451407) (lf 69825364451407)) (node (lf 3449251) (lf 855760901323079692) (lf 3449251) (lf 3449251))) (node (node (lf 3422871587) (lf 123153356161029) (lf 7674674284960909033504) (lf 3422871587)) (node (lf 5436416071) (lf 117655797940278) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 124804636573718) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 7010510423617259749390) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3506547) (lf 8117306064141126238228) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 94566053691436) (lf 8117423173124600873008) (lf 90673421238057828838834188)) (node (lf 132505178579145) (lf 8486466156383682871372) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 124807320944700) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 98964972421172) (lf 738672808569372694) (lf 14161240211)) (node (lf 828761849185206420) (lf 119852807913518) (lf 936853182406590526) (lf 828761849185206420)) (node (lf 123159866687688) (lf 1035953265466703956) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523817079) (lf 675616913946230796) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214764557) (lf 119855827861582) (lf 6789194537325686030362) (lf 2214764557)) (node (lf 12819308721) (lf 9371909858729212428340) (lf 12819308721) (lf 12819308721)) (node (lf 53332555800609) (lf 76972458213388) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326229) (lf 7231790287708884205582) (lf 3326229) (lf 3326229))) (node (node (lf 99517413531813) (lf 1144039658604183652) (lf 8117504229121800667168) (lf 99517413531813)) (node (lf 14564335817) (lf 126451891093558) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 1022418280818081818) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 855761998687207438) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548899) (lf 3408207) (lf 990869989521588238) (lf 548899)) (node (lf 8412490009117514285188) (lf 1080990363466727526) (lf 990879885260718112) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 918836583800078394) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 1022424877887946778) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403045515) (lf 3424633) (lf 7674593213570546450452) (lf 10403045515)) (node (lf 97318390243469) (lf 1080958476085788716) (lf 8117504237917893689392) (lf 97318390243469)) (node (lf 132506252353681) (lf 8855419052257054507084) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523735087) (lf 120952923586620) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 1080962875541815348) (lf 7674593214670058078230) (lf 83418980840614172431630340)) (node (lf 1098979476296204436) (lf 981902372551442478) (lf 1044939574134685758) (lf 1098979476296204436)) (node (lf 123159866572952) (lf 126451891093588) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523800663) (lf 5903651734897633214476) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241624097) (lf 131950455947342) (lf 792718203121172506) (lf 6241624097)) (node (lf 12752191664) (lf 8486529193584326639668) (lf 12752191664) (lf 12752191664)) (node (lf 53332287299617) (lf 1022438071088152588) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 5682272792713718054926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 891790797853736974) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 139646903238776) (lf 855774095462613028) (lf 2751782949)) (node (lf 100344827885064449117683724) (lf 1008908577555513402) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 1022435873407041568) (lf 893003) (lf 893003))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 81370169180180) (lf 7527046280383705464964)) (node (lf 91277957880799342247591950) (lf 1080958476622889004) (lf 8117423177522647384120) (lf 91277957880799342247591950)) (node (lf 14698569875) (lf 123151745450062) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 1022435875957178438) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 126450682740741) (lf 828744801116946454) (lf 1677910037)) (node (lf 94300641405253634983526424) (lf 126451891093550) (lf 990906273539784784) (lf 94300641405253634983526424)) (node (lf 6510321755) (lf 8855473100950141190230) (lf 6510321755) (lf 6510321755)) (node (lf 2056411) (lf 7674566187574735667212) (lf 2056411) (lf 2056411))) (node (node (lf 6375612439) (lf 126452897726548) (lf 7969849208440028119066) (lf 6375612439)) (node (lf 97926681079912863791333380) (lf 102262634922038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 1022435872199081998) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 6493947546356924235790) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3490145) (lf 675621314274443284) (lf 1630343)) (node (lf 15637749925) (lf 810742496161595436) (lf 882796790993616934) (lf 15637749925)) (node (lf 130306960629901) (lf 8855446063959214129210) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 1022418281623388198) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 1080958476085460999) (lf 972858889681436692) (lf 2214731789)) (node (lf 16174686381) (lf 125351036895278) (lf 882809985133166652) (lf 16174686381)) (node (lf 52232641372183) (lf 1144037459110920270) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 5460875833932270125068) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 1008908580038639674) (lf 936831192174034966) (lf 14563877013)) (node (lf 1126004372998078618) (lf 837768491972378676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123160135155916) (lf 8486529217773582450784) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148555360443678910) (lf 828739303558807564) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960982613844475918) (lf 117656804851798) (lf 7674584212968361459744) (lf 10551960982613844475918)) (node (lf 98531217821732469624815622) (lf 117653516222518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1022435872601735188) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 8117288046444081840142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187973) (lf 3391851) (lf 7010483405318030360596) (lf 1187973)) (node (lf 1417261) (lf 1144008871808253996) (lf 7674674293757002055728) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 112158239735884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 1022438073504071728) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252850316) (lf 119855827861550) (lf 720658407778156566) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 1080976068271767598) (lf 114355518177340) (lf 33538930286613)) (node (lf 53332287348821) (lf 1008926169741606996) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 6789068428839538032652) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983751221386) (lf 1035940071326973957) (lf 7969714100451206758426) (lf 981886983751221386)) (node (lf 4228341815) (lf 1008905279020580916) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 9372026979807314968678) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 936825694615896076) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1144037459715145824) (lf 972865486348320800) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 1144034160575987766) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 1022435872735952918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 792711603769704462) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 7305766415188206534670) (lf 1335429)) (node (lf 1368103) (lf 1144040757645852677) (lf 792723698397610020) (lf 1368103)) (node (lf 14698520779) (lf 8486421110491804434490) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404873) (lf 1130524463084568602) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624369291) (lf 3219847) (lf 8560081965106489327636) (lf 13624369291)) (node (lf 792728653582860428) (lf 8855401020266358947884) (lf 990888681353740336) (lf 792728653582860428)) (node (lf 1080987069898653840) (lf 9371954907919625748556) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114718439) (lf 1022424880303865918) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966046916740) (lf 98965107179572) (lf 8560036930209727168534) (lf 98966046916740)) (node (lf 31339772698647) (lf 1144031961552699438) (lf 936856480941473860) (lf 31339772698647)) (node (lf 12765570287955624935450) (lf 139646433427540) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241624077) (lf 139646903238734) (lf 7674674281662374150170) (lf 6241624077)) (node (lf 12349472928) (lf 1035926878395613236) (lf 12349472928) (lf 12349472928)) (node (lf 123709890961617) (lf 1022399588314824718) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408159) (lf 6789077437138304417806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 565253) (lf 3539287) (lf 972855591146553358) (lf 565253)) (node (lf 3288670245) (lf 94561624244268) (lf 7674638259462424887334) (lf 3288670245)) (node (lf 121510062301387) (lf 1144016568389894202) (lf 121510062301387) (lf 121510062301387)) (node (lf 811083) (lf 137999447474208) (lf 811083) (lf 811083))) (node (node (lf 3154255887) (lf 3342721) (lf 855765299369590804) (lf 3154255887)) (node (lf 1450033) (lf 837768490630152238) (lf 8117450199120411656248) (lf 1450033)) (node (lf 51133264076869) (lf 981902372551442510) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919390896) (lf 1022435876628267088) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797333) (lf 131948911968263) (lf 972859988790181910) (lf 2214797333)) (node (lf 12416622745) (lf 139646433427502) (lf 8560280160873489334360) (lf 12416622745)) (node (lf 6241869901) (lf 9372026971011221946454) (lf 6241869901) (lf 6241869901)) (node (lf 893021) (lf 8560009903114404757516) (lf 893021) (lf 893021))) (node (node (lf 1812127759) (lf 8926462036) (lf 891797394923503642) (lf 1812127759)) (node (lf 125907840344261) (lf 1008918473160097846) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1044959917650018318) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 7674539167076483022862) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598021) (lf 3391845) (lf 693635710502256660) (lf 598021)) (node (lf 8560118009301034123428) (lf 8264952087519248678956) (lf 91265773830182) (lf 8560118009301034123428)) (node (lf 8707854109071898132620) (lf 8855464078357723643962) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 1022425978204897318) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 94567060668460) (lf 6493947550754970746902) (lf 5436088337)) (node (lf 1080961228892078224) (lf 918836583665713198) (lf 990896377800671292) (lf 1080961228892078224)) (node (lf 103367511432038389123694614) (lf 126451891093582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 6493893502061884063756) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1080966174210916410) (lf 8560262110191096102934) (lf 7969822190145161576596)) (node (lf 33539064504365) (lf 8264979113515059462196) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338139) (lf 8855473106447699329120) (lf 6510338139) (lf 6510338139)) (node (lf 8523817073) (lf 936825693676208140) (lf 8523817073) (lf 8523817073))) (node (node (lf 270353) (lf 119854821228549) (lf 8560036935707285307424) (lf 270353)) (node (lf 963880284776317062) (lf 126450682986550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 1044959918052671508) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 738668408241160206) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253521) (lf 3539307) (lf 8117288049742616723476) (lf 1253521)) (node (lf 26941055082509) (lf 8855274919476792344620) (lf 882802288551755824) (lf 26941055082509)) (node (lf 62127843434569) (lf 1008918473160163404) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676941) (lf 1022424879901212728) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 131950321729582) (lf 7969714098252183502870) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 117653516173358) (lf 1044953867785797692) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 119854821228628) (lf 66526963769429) (lf 66526963769429)) (node (lf 958517) (lf 7674512144379207122956) (lf 958517) (lf 958517))) (node (node (lf 6241394715) (lf 1080976069815566412) (lf 738675005310926874) (lf 6241394715)) (node (lf 8523341883) (lf 981883680853753908) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018385) (lf 1022398488668962828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 5534689832924518449166) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 1080989263820882020) (lf 8117423164328507850784) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 123153356161078) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 124804636852246) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 792711606051405838) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 855762000834707470) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 131950321795184) (lf 7674674287159932289060) (lf 88859811120685952419553286)) (node (lf 981896882577490058) (lf 963872580610670650) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1080992019110461640) (lf 1022408385615937568) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3020038157) (lf 3441021) (lf 8117396136133673811988) (lf 3020038157)) (node (lf 1062944631225090188) (lf 9371927868729675431980) (lf 882806686598266936) (lf 1062944631225090188)) (node (lf 6107603027) (lf 8855473095452583051340) (lf 6107603027) (lf 6107603027)) (node (lf 7584161841) (lf 1044959920871243838) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838659603) (lf 112159112134710) (lf 8117360108436166410262) (lf 5838659603)) (node (lf 65424633159703) (lf 1144034160575987758) (lf 8560280149878373056580) (lf 65424633159703)) (node (lf 121510733373595) (lf 8412724221582542372950) (lf 121510733373595) (lf 121510733373595)) (node (lf 139654554501334) (lf 693631314737446924) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10478164998019837231116) (lf 123151745449989) (lf 8560117997202043240474) (lf 10478164998019837231116)) (node (lf 13624713411) (lf 1144013269855305780) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844560) (lf 1022408384407977998) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522847) (lf 7305586271203111387150) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3342681) (lf 5682272796012252938260) (lf 1613957)) (node (lf 7046832169) (lf 94563637510188) (lf 828753594928267302) (lf 7046832169)) (node (lf 121510062301381) (lf 963872582892437562) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 124805576097828) (lf 1958125) (lf 1958125))) (node (node (lf 79174434898054) (lf 918828891043889196) (lf 7674737328758622568468) (lf 79174434898054)) (node (lf 62125695688721) (lf 1080962874132037678) (lf 936849883871707192) (lf 62125695688721)) (node (lf 102762974726248130400632900) (lf 1144031961552699470) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 990910671921840216) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 8053506055) (lf 7969849206241004863510) (lf 5972959257)) (node (lf 11584834534455804051482) (lf 98961684086836) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510321741) (lf 1026940569861783642) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 747674507984289804) (lf 2089087) (lf 2089087))) (node (node (lf 6375563279) (lf 981902375571374166) (lf 8560226083593100328986) (lf 6375563279)) (node (lf 1026932878448541828) (lf 112158239719478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022407285298987028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506479) (lf 8559982882616152113166) (lf 3506479) (lf 3506479)))) (node (node (node (lf 335897) (lf 3539301) (lf 7969687075554907602964) (lf 335897)) (node (lf 3959808043) (lf 837764092583657516) (lf 855775194974240806) (lf 3959808043)) (node (lf 52232238784583) (lf 1035930176930496570) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194661) (lf 1044926379995193382) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 8925921326) (lf 7674539171474529533974) (lf 11879456911)) (node (lf 3959873587) (lf 1008908577555300398) (lf 972885277557686332) (lf 3959873587)) (node (lf 135804250415255) (lf 139646433427534) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 7305550241306580729868) (lf 2056403) (lf 2056403))) (node (node (lf 6107389979) (lf 102263642062906) (lf 6051252716781923729434) (lf 6107389979)) (node (lf 4094124077) (lf 9371783757939645825076) (lf 4094124077) (lf 4094124077)) (node (lf 52232909938767) (lf 9372026976508780085344) (lf 52232909938767) (lf 52232909938767)) (node (lf 1729451534196801632) (lf 1044912086343712780) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 123156108083344) (lf 1035951066443415557) (lf 8560081971703559094304) (lf 123156108083344)) (node (lf 1035945575395639430) (lf 1008923970718318646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563297027211302) (lf 1022408384944848918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 8560027918612425900046) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646745) (lf 3391859) (lf 738671706776043540) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 918828890037256236) (lf 990888681219260464) (lf 90673421238059478307651620)) (node (lf 101553901350691461298454544) (lf 112158239785036) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 990893079735795768) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 9060679726) (lf 6789140491931134230550) (lf 12013723795)) (node (lf 134702591025317) (lf 8053702702) (lf 882809986878046270) (lf 134702591025317)) (node (lf 103972048137830297584074776) (lf 1080987063388209236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 8559955859918876213260) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093861901) (lf 1144026464464650316) (lf 7010510430214329516058) (lf 4093861901)) (node (lf 8523341871) (lf 98964100251700) (lf 8523341871) (lf 8523341871)) (node (lf 6510338081) (lf 1022408384273760268) (lf 6510338081) (lf 6510338081)) (node (lf 3178773) (lf 6789068429939049660430) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499043) (lf 125353252028516) (lf 882793494203629600) (lf 99517413499043)) (node (lf 14027399365) (lf 125352379449398) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1130491477735243802) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 7305739393590442262542) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 7969876223440722624526) (lf 1597579)) (node (lf 1035920284480454790) (lf 1144046255673950320) (lf 936838887815741476) (lf 1035920284480454790)) (node (lf 51132727140365) (lf 102262635085882) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110232232) (lf 1130507970812559392) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552835723) (lf 3359103) (lf 882786895388966932) (lf 112711552835723)) (node (lf 34637904994319) (lf 1026915281094344748) (lf 101161378480184) (lf 34637904994319)) (node (lf 14698602707) (lf 9372026965513663807564) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 1022438074846249028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963853893275631750) (lf 117656670355510) (lf 7010591492808599076886) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 1080989262411497518) (lf 990900775981645894) (lf 93696104730988573316399126)) (node (lf 9224362949183415074970) (lf 8486529212276024311894) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8120901689) (lf 6789122472035066576908) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228128795) (lf 125353251864660) (lf 990876586591354906) (lf 4228128795)) (node (lf 8338874188302428700867) (lf 1008908577555300406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709555343520) (lf 882783598934523918) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309861) (lf 675618015739559950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3473755) (lf 675621311992741908) (lf 581639)) (node (lf 12416524455) (lf 94566053429292) (lf 8117396146029278461990) (lf 12416524455)) (node (lf 121510062301325) (lf 981886981401952314) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 1022435873675477028) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 1026915281966759980) (lf 7969930269934786052116) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 5234933806) (lf 8560262128882793775160) (lf 11216124826914660876304)) (node (lf 1761367) (lf 119854821228622) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 124809334472796) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 139647037456438) (lf 8117450180428713984022) (lf 12416393367)) (node (lf 105015911276699) (lf 1035926877187260468) (lf 105015911276699) (lf 105015911276699)) (node (lf 761941) (lf 9371981937213971415130) (lf 761941) (lf 761941)) (node (lf 140204511772910) (lf 8560081960708442816524) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 6375858199) (lf 1035945571099918422) (lf 990876586725834778) (lf 6375858199)) (node (lf 47834057990211) (lf 125351037091894) (lf 47834057990211) (lf 47834057990211)) (node (lf 134705812644037) (lf 124804502355988) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260721) (lf 7010483402019495477262) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187975) (lf 3457383) (lf 6125039689778361270292) (lf 1187975)) (node (lf 11611234443) (lf 1008900880973873196) (lf 8560262118987189125158) (lf 11611234443)) (node (lf 52232104501263) (lf 1144016568390189114) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 138000520937520) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 112159246352430) (lf 8559982887014198624278) (lf 14026940557)) (node (lf 12550824099) (lf 102262634922030) (lf 990900775847247932) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1035945568885194836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 5682263784414951669772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102264984453258) (lf 112159246417996) (lf 7010483408616565243930) (lf 102264984453258)) (node (lf 499765) (lf 9371864822732938641460) (lf 499765) (lf 499765)) (node (lf 6376087631) (lf 1080989262948466788) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 7969876222341210996748) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 123154228772960) (lf 828750298675085344) (lf 11208532131)) (node (lf 5973286983) (lf 1144031961552699446) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 1022421579084578838) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 7305658328797149446158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597722763) (lf 3539315) (lf 8560027921910960783380) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 1144008871808450604) (lf 855780692532379696) (lf 90673421238059478307602444)) (node (lf 132506252353741) (lf 8855401037858544992332) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735143) (lf 124807723647036) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 837768495663366196) (lf 6494001593950499291158) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 123151745450030) (lf 972881979425620030) (lf 1098979476296319140)) (node (lf 1008925627905540248) (lf 1080989262411497556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 7010438364923710062604) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093911061) (lf 123154362794062) (lf 792718200839471130) (lf 4093911061)) (node (lf 12819308705) (lf 981883682867068980) (lf 12819308705) (lf 12819308705)) (node (lf 6510321745) (lf 124803965485068) (lf 6510321745) (lf 6510321745)) (node (lf 3162391) (lf 7674512145478718750734) (lf 3162391) (lf 3162391))) (node (node (lf 125905692598437) (lf 1144039658134208519) (lf 936836689732173856) (lf 125905692598437)) (node (lf 15638077641) (lf 1144040757645852726) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 1130504671874973722) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375437) (lf 882783596854083598) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p36500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf042e953c382de0604828533b81360d847a9533987f601ea44fc21105591ee639487b906964cec16f82e127f51f569dc805c8f731ca4328826104c64ce23adc8810fa91406280875b0f724f0c3478ab9171e0de45a18371278920ee123861e8eb75034280cb970a024f0c55c875b10760ddc981486790ce2254403483b913e14cc5bf47d9908a1f623adc89f16fe4f0ca1088a30eb620ec5bb84970a56501e0aa850c9073127426547658bc61872280c50110721d94448940714a619942918361284e1cd2280d3c3113e14045bf540b8e521a34a0554098daa0d12280d4090a01501e39494070c6e19b45c9874b2831501e12e889f16fe4f0c394890d2812140441d875b114650841a286d505be1d0c5cb874b17260b1ca038291070e091410445018a461402a04c89f02aa2dfaa03c25d28420b1c1488387071607fc0a4833090d721ac31a53c78d1a1cfa44fd4132842227c3b2889106f22e5ca14834102ba505448693c70a46150c5bb8b5d0dda198c39a83610e96294c5c982c70cda0a54052806f00e2036ca0353c7921e50a40ae940915724f0c9e394232061504e48694152852056c0ae93c328264b4439993030a86043c857817f031247c47ae81d5014950a69af8729121e24349fb9429069550ae1e09026a8430de4a108b96a8531ca43288261266d4fde39486dd05be0b849fb8520a84f1bb45bb48938eb6224aa12c8a11071508e0598b68a8434f0c55c941f96861a1c9b9535f8e52057420a935f283b1ca4131815d0695506e039807703ad5066a058b96a82b2e0c39494150eaa1d345c98b97282f1a343a2541586f21d345cb4847823244ea3b0c761108d504e55c8371168550460599030a81f03d409153c58422495a280d3c50a1913f627e80770a015036394940b86f21d129e1d3c316f615945b453c3a7862e5c270c7290e260de43a144db89c21b4c26d5409816a01bc03880d701aa501e198838e8baf16942eb54058e261cfaa01c2410476171a10ec5a90b5a0872432c76510ca18d2a00c7350c6a224445088649083210499e9372a7ff1d8442053fd912a20ea9fdc41527ed4fe6047815b27ef104c01353f588221034013448f891e20ea9f9c02302c14fc62fa85d4a7df16ac2d68026a7db2264401c8731005196e32d846d27d7101c04d8428a7c719cc9cb53d7892e14a428553c78a7e2dda3efc5a70ce24e5a3dcc7b9172e1f7c1bb8ab88fbf18dc32093d7048208ec11e86470fbe199432c865d0cc6294c5c98b8b16ba0a4c2e4843b0d651f7e9eb87b9172e4fac120823d0cea191c31b820f0e961d345c98b830d161acc55c8b69171e11fc5ae84070fbe094c9f147df8b4a18d4433875b0f62216c45182ad0bae117c39d47b9a7ae08ec11e86750c8e18dc107890f0d1a1a3c5b48b9315722e3c32c8b43044607941b887b916aa0de49ed47b98e1a095c16b875f066a0d5c9e3475f8b4a1f7c3f1875b0ebe1ec442d886b055a175c22e86348ec71d8c3dc53eb8e122d0a9f4c5d527cf1ecc9f2c88910b94f8e9ce8a52a7c3095c15253df84a60acc15253dd8c8e18dc14853db8c8e190c1a253d7921e4f5c5cb868f04410a9e1539345a68a18d2153c7b101660a9a9ecc3c10bad4f5e487874b17261a2c11053d58a1e4f4e31a883f27a321cc43553cf84ae0b5c19e53cd828204729e5c74b172d4f2624a84c8a78f0a4452953c5892e2dda949c69b0d2a4a4a9e1c56916d14f0641c88a111214efe39d93bd05551ed643987b4a77b1ed443988a48437011410d53bb865201743eb93b990e21db29dbc39507a1177602285dd04390c1e01a823b03be082217ec2fd0d9e0c1a9dac045047a086a9d9c49f0a354ec607980f10dbd4ebe16c8344a75b0fc424653ab8daa1b7426c53a98066051403d53a78b52179432953a583be081c10293a38dee0c029d0c1df040d4e7e18082fd0dee091c30e539d847a08ec148539ba66a0f549ccc3ef07e211229cbc72904ba194a9cac045047e01ea084c0ef02114e4e11a8324a72303bc0a28108a71f011c1fa807aa4031a5c34d9200a71b16a439287110dbd4e2e07782f502114e2605180a5270f19cc14840a38062028a3ccc88f0f314e0e11d9382a70b0dfc1c1926ca70701140ef821ea703011411e82208fef22343fb537f88f601ea9bec33d03924dee3ef88950f1d1ade3ee87e50eca1d8444888410a1a143c35b86270e694de61b580b303894dde12e829705220d2c04080dd01494dd60f6835b0eb94dce38483750e754dc61ff807aa6df4dbc39a88910eca1f7443a83350c621b129b7c6250c521b1419a936d90f222243f0536b81da043a3aec53d07461bc404d85a30b7221443ae87a710024d3c9b4c63308554d9e03784fea6cb201431a876110d94d8e24f87270a42104c1e8536191421f72247c75b114512262448073091d4d7e36e8520a66f4cdc290535d8e5209741a4534f8cce4d3a9a5c5a30de619849a5535b85b20c122e2c5a70b894d66393840f0a3d4d5e3a68d6686ab0d5412a8338a6ab056419e53538232070a9a8c8950fbd4d3e04d827ca69b0b5419a534b83da16e29a4c3fb0c3d4d1e31a88a3268b22544335343892e14ac285534182b20ce299fc8a1113d4cf63b088a6a677147c36e834aa673147c99bc4a5094e009a99ac39b07ad186612b8255147d185e30b80790c31) (ReplayFast.packedGroup 6 0x2aa086c03302190476021811c822300cc08845c78b4e171a2e5c5a70b9517be2d485ee8bdb16a42f645eb8b5217aa2f4c5a90bd1081601a8204841b00d41064209806a0822105c03504150ece01b83b2876300dc1d843b7806e0eda1dac03707690ee601b83b8868b1ca41a243478e520d1a1a4c72906910d2e394834a8b93169c2e445cd8b4e1732870c0412965395e3939412843b011410e4a1586ae2852433c8670c692866281859e942b056435b9340926f1594059902690bb0de45d2476d98061d24600476b86f2058a3acc53f0e6917f63318bb4816b24b405a807115922fec5ed83d5178202e405985fb8aca50aa004c75900110ef606885d486532b245ed8bfb07aa2f0405c80b307823fda15ac0d1277502d630f80b50442048403d82b5077a0ca4a5f94c2877b35946008b2b21fe34b2194c71d0e36140c93442b5817a048411082b5046e0ca450c8a151aca30045958d2d04220464883910107d60ef487081d50a0a35542c29108877b0dc409a858b00ba1dac44088ab0f7a204c3ab82bf08ee094c9de43298bf60ad409082210e3a1c6c3a985fd06520ef428191228bfb52fc91e42b58242088430f82b51aca30045958d2d023252ea15ac2b50bf71d4ca5e8bec8bab0f74a2042b58242088430f8749056a443c92194c5061a14141de85d50232349a2ead2591cae1a0c2ea885d11121ecc08c85fb1a5e0ab41bc8257186917ee0d181d5239d0ef608c8b0a856b1d4c15a8329842252f46a742b596160464894871f0a06453a05ac2210ea24a140378125287a2b2c5fe8933126e2f7415a83290bf617f434a922f24ce17449dd9283015e0f4c7f5801f01690ca649b8933024a49ac94592350eaa08ac1948bef0fae074c43891d70eda033c02e928107d2050494642b5a4ba0adc15a829d0d2e1a6c95c902d277602d41de801f07a64c6aa1ec06f2982503c09e8123003602d4a1e94c90d2a474c7f5819d230553268c491d7033a3fc2a1ed2010d2e1a6c816819d236d4a163a88221024201ec05e94c117fa24cc49b94c9250217ec2fe869524ce532c88a5281a98249ac9459235223608ac09593bb07ba0f8c942943d2501532609094c10d2e5322a65c12b2775532609087550d362fbc8a481d52402069c99554c1a992530434a922f24ce0c3c88a54c9a4ba1a5c34d92b9061e4522a63c0b50112022c32954c5a4861c7c92f525d8d2e4972a61d26b0e3e4a32a60d23524d60c3c88d54bf8a0a52f60ea838ea4bb1a6c92e50ff8232084487f54bb8422443aa5cc64b04c6098436f94b78942128c01354b5a45a49941879110a67b4b7c2e8924c901b1a14231873b267a2032a59c0d9295d52c61cd83d0a95f022c05b53bd8d0e15a40599373277a0ab2a56c40f0a420d0432942778cc207b413b54ab8d0652a6382873aa94f101c2358462a94b4ccc91585b32629528e1f983f9073d5286a508181030a3bd2a50d0c902fa3db285dd0c31f06116485d549fa02e4bf422c92faa93b45a487881af1f8d526e009801502c152662d285d58d061c3410885d4a92f15a439d549584224912a49c18b0e695246163825d0525523e90990f9061e482aa46c7c70f5321cc3d4548b806200dc23f8452a913102c9a1548782e237d2a42d15920c205c478e534d84ae4d32a41c68b0d55202e439880aa903095c19a547fa8fa3c840b8915ca8fb05a40be8f0c89a3134436f547b84ae0d9419a54798b2a075aa3bc2c7053151d632386aea8e71ed43f1536da6da1b129f4c6830e1a08449f482aa8f5f22843d7547183da38daa37c2271cb11d063468740a8db1a2c2f5546b90ba2224404485390e6214aa34c67f0ba5519e440876b00b9510623b944100b9511602e944503dd51964288889112d518e09f807a8eff22343bf546190be20fa43bc89510ee1b12a2fc4c512f51de64478778884f101c213545d86a629a2a2dca5506a629caa2cc52728b13216673853b19095166297852b18dd511ea23807aa8af121c03d47cf91121f3a43cc88910f21b12a2ac85f0fc5514e4088773911e1dcaa28c14b01c201eaa27c8d106ae2562a26c0e300f5512e0e5838ea8931a9c1c7544782960e3aa22c7990ed1510e9a887cca77301749dc8834a8831dac44088128f3722043cd543f93fa280403d543d872a0f4aa1dc14d00f50596393872902c7059400d8162a8730b34165807aa86f127c1ce83cea8431c9c28e851b0c8a5082a1ac2e105be4fd23f3c2d702b24d5428687e70fd6210a414d43508ca16142c584cd038e20a44448790a86b2024405888910e620a43c984cd0b12071aa19c7250e221a3c3a0540d8e1e5032a18c88910511f763ee850116a95026a048740a85f2124406542d81ca01ea9e5c7eb0fcd1f763ee8a530cda2e4c9e587dd14a619c45c585a30cda2e4c31d86370e8a1cfca0283630df61c445bd8b8f168619dc16b8ab90232084418f93f127bf1f4442fc87310bd1f761ab87dd11422244a178b97285a2e4c12a863b0c6e1d1439f83630e222d0c55c8b8f2852084434187e30f6a4f7aa16c655285950be3ee88a111220d5c32a874b172650b6335866916ba2e2c37585410e694f4631a93d10fc51f761ab87dd04aa2d0ca14c2d706ce0cd2a11d361112150863698746a8334fbc32953d98b4a4f62a0ac0d7016d504e32486d90a3d503608c831ea78b)) (q (ReplayFast.packedGroup 6 0x4d0c41f883d1016217ca18887908ce118444685d7099202cc05883eb045a0774275876f0f46084aa65c4c9299350c441e54c7829a140aa62c7c10edd5306a608bd0a987051408654c1a9124ffc453873b06ee2b22a5fd4af0a1d52f604380baa9774ec408654b38ede1f0415e54b18bee4efe32f93bea58b1c7c38d92c4a6634cc495e54138a52504c9c5549184060bfa05ad48b016a52445e0806f0abe15942b48be317b6300c24f84fb0e2649ac26e8645027a14642cf85430919524605a80750c3e30040379490a95f4f0439a54ad8cca1cd28ded1910e3a46f2a51c11b0efe1d9aa48cac9178202e40598ffb0e3a40d2a45cbed0ea6300295cc087257151b604380b6901b03d40af40b5816a2034a368bc090bb198c42e941584ae5052a36d43d17da157c2b2856917c62f6c601926b0e261914a36543d8aa62f02a0ac3590e6a508c19c480d816a51f45fd8ac9178202cca0a8bfb15921a0c05a8469287a02cc4068c0324d61c4c3228bd128da11545f1547d81b202e2a3bd35106c60de45d2825702b24d143988338a8db127c28c85210b1e4fa222ac40b08aa4d0aa34c80b107d50f6a1e80b4a6631c74998543d8922038c072838ea86f1274297942b8812142a406c3772956229440587050d0602cc4068465080a102c20383c117c62ed45ed849f282f150c28c541597b60f54a154455907e202c23140b597f62b2434185a5016a1db438984550e7e1d0c3228bc10abe154c5f18bed093e14642a1852317a22ed460086e70cc6101c42e940184ae0d64a00540984860832a02c24b0c353f5624b85fd8816142a22ac45518010b1616282c100f511565648bfb178202cc22a861717ea17dc81a80b90176035400d8087241204748e1819b22a911565e8876d016a1c4c3a98bed0e860de45d283630e7e190432286370dc62fec37f87251592169422a8fd50d9a1bdc5a0835305aa4d343f08879092e2f8c28c85230a8617f4a024fd5978217141d0925d279a50242728be3092e14ac205941488ab2b243b680b50e261cfc5e080b30c82191431b86e30e4a187c0388247017240ac7fd8fd50e3e115437b8b4105d204447c14455a05e2f042e683a124ba409c22a940917c6125c2959415a686504e25b940f903e20f2a04c49f0a421b7c27180fb263550161b18379174a0d4c39a94232699500e011811ca7e315a45e053e989ba4f5e07a811ca79f1dbc3e082be838f072c0e353cd89b61364251811ca78f17cc2da53c5893e14629dfc3a30b690ca632e8734816b0ca405a53b781c2075a194c11717b502d605a8c01276e1c745ed8ac917f624c41ea8bc106520f0405980d71fed4ef612b833ca76f02d49d28c01258a1c7c2819330a7671d2460153a58496187a9cec0d701714e6e129886a816b24c405a41178aca2f0208ac115022e00260048766a71710249eb48298aa620a23afc6890ebd0ef601f83bc8bab00fc2ea53898e5252b29bbc72926ed285612a8a14a6c70104a6347e786ce1f9a99bc687277d22be3939336914300d49d2489580624e22447c5a527d1223638593c491131c94a044887808e4e6a440c04726c51d76333875c90ff05fca3e487d8b4a51a243dc66d28ed21ce336949090e309749ce486d86ca4f3a42cc145271516d62d185b48ba716942e941f1805a07c20f7c02d03dd0e9e01783a6874b00bc1d243a9805e0ea204ec0290139046e01d811a820f00ac0834215807a0852109c03d04250eae01783aa842f00f410b43c5807e0f121e3c03f078d0f0e01f83c28f0f22543c3481d912a2072427c895109d2126450886c904b228442c4815914220923e5c8a10f951e36450878c8fe321c43f8479d90e21e723dfc8710f7d1fee43888148ff321c43fd47eb91021fe23e9c7eb0fa51f263f587c88f5b1fac3d647978fd61e5a3c5c7eb0f1520b6424882c904721244114805909220123cac8490f291e26424878890d721cc43548519112221a3e2c8890f89207e444881e8feb222442847e98fd21fd241bc7e9106d20663f4881890c71fa44574845908a218a3e0c8450f811e8e42287a28f3f21143cf47ef911e1fba004c88d00111e8644687a08d8b21fc362487590fa1b12437c87b0d8921b643a86c48c6b21bc31a486990da18d23b8c8690c6901763b8805c8edf1dbc02e47698ed201723b3c76700b94ebe1d1865f0de210ac049829703d216e29d0c6770b4a4fc22dbc5a30b6d16e62d185b8a6eb199c9ba5391808e52c29b5c041295d4cd62d594a2a637010c9e647418e4a1d0295cc04128294a362d4946ca51719aca455285808e50da941c725282d4a0639293c6a4d71c94a0252698476086a933c5a72805497602393b6a47b010ca0752358e4e4eca917c729275d473e11d93a0a21f00cc9c841098066042210fc045043d088e022822287a7011c1e943d7808e0f5a1e8c04707a10f3e02383ce87ab011c1ea5109808e4cd23a1c7250e851d1639287448e7f1c9439f47478e4a1d1a110c0450441081e01a82068a3b1c9c28e451b8e4e146a1a6c7290699148639385208a331c9c28c451f8e4e147a054c0310151029601880a483cf16b40f3439f8b560e7a087c033021d042e019810a8177010405d45f18b5217c287fc03326d5047e021811e8247010c09141218086048205cc041017102de02080b6814f00c405340ab8062) (q (ReplayFast.packedGroup 6 0x58a61bc8742a7ef148420a93f6ac4f127c26c56258ce20a52b11c11922555886304868b0d51587e346926aac3b1c6c25b561b90a620fab0cc5b50846201442a5617848e0832b0ac3fb0771584e1698848ac23095419a535386ea4d4ab07c6d505fd583616c935b05fe0514085560b840658263388290aa5719c4a9555578e52555a9abd3571a9d581ea4c821110c21f4c18f547981c651e2b02d3b12bf1580e07c80f70dbd580606a80b6abff12cc0758106abfb18dc322844c88a7114c31e844a888f111c21a8652abf70b7c130834aabf3050c08555f78ce2171aafac02901961d9aaf9c5db07a157c62ef84d307a557be31f8651089d57b630f95eb8cd21872af4c58f0d5d579e37b85ccabcb0fd42f183d0abc712cc1c983a4abc300fc01d9142abbf187c03a8504abbb154c2a88aeeabb70fd41ea55d98c6e191422755d78bea34a2aeac63d0ca20a421c2c32d0709574e21884410ca5574609980eb098a046a437c85f10dd573e16e8330ab9b03ec36f55cb8b820822ae4c5c30c41571e077810aab8b419c0c491e0ab87170c1da55c181020292adfc3d10c121232adec07f01a602daaddc0832b73037c05255b784860822adac245040d4ce601b9338ab67170c1dc55b1893e1372ad7c2d726dd56b67538e530ba23af2ad5c4c31d6556a624e849519e150f6377943cab4f1b5436e84dcab4b095c15455a38cba5052ad0c1d903dd567e1438206ab3b373c1758e42ab370dac12b937926f60ce2accc147022113fe0a584ff00e6075aacbc2e10695565606d80aaab2704f4090559181aa02e2ac7c08102c1563618d958b8f961f0aac4c3770d0e1ceaac3c1af1f7d56163e282eeab070414177552385a6548aa9bc6ed2a6d52b61b094acab031254a9a54ad8dda52b2abfc34706921b54abec6470e8d55ee32f955aaaf310242155577820a12eaabac0fd0952007c0b05573a9720d12a29d453013955c607a811eaadf0b4c18d556d84ae4d02ab5c585084555a62008620aacf07b437985b6a69b0d4c9a655658be616daab1c36b04ae4d52ab0c6290675557e3148734aabb125c286555b874616e2aacc2030609555e16c94b9245d5556205868908cd554e247850eaaa30844a0646c58fa61b12aa7c0b3080e0ab43b18634aa9b1ef43ad832aa9231bdca48554ba9720d2aa8cc7492a314f6e3a187450daa4f6aa81c1592a05552638a86deaa8f1bdc2e2450b8c5e142aa92c6ef0cca5492aa2c5f32931550e1b18742aa8301fc013553f8e1a1c0c6b2552d86f254b43a2553d84ae544aa09c6ef282554ee38487031ad554e63429372aa6f198c39a5535823254ce27484caaa6313a425b552f8cc652baa96c647245d210616c834a8fcf05643f3850d0c5a2102a95c2030b8d54a638a85eaaa4f1c34108949927bf4f7c18c552586ba1cd2a91c5a50e1a21e2a90c2d9068d547e1af8b94aa3b1d343a98d6aaa37546c3a987491aad546e6b595198e9a35529cdc6892735545e1318348aa070d64a81551584aa0d5ca14551381661a2415455118dc61bb4685550f90922242a86c2d72819542e03c80750a0d53eea7d8c46aa13046441c55078ca20a52231c40b01661a24231550585ae0cdaa81c6b7066d54061ac9198a9ff050409054fd86e20d9c56e54fb8ea6316aa7cc1c50f2e210aa7bc35f06b22d4aa7ac23f044153ce038807503ad53c636386cf27b61d1aa77cb190ea62caa528c35f06c22942a0cc15d02b60d04a0c54ed82a60cdaa75c2d9060153a68a681a3205d539e09e811ca9170d7ca4544c9892a1322a72c20329c719c42e654e186f25352a6fc66f0769537624a84b6a9b709741a254d985b21b7aa6bc0890175535612e922ea9a7020c051541783ee0a423b6c40f282d02d605a94c70ed90e661cc83b0a98f1c44347873ea9831fac409548b820a064aa3bc25305514fc62f485ef0c6e499c9f8543d820a0d7c25d87351046226a9f8c21b03be171a9d9c395079d4c8e0a9941497f71bac32e883f10a616dc0f482fc97831b9424e84e9022d24be12086209257006c05d41dd8482086a05ac1dd27e202d403b8bc1125615942b48bdb1806127c27c926b0e261914991492b97f62f0405a892b17b60f046008bc100e62b2405c80b3204e0fcca1e492b980251dc9d941dd97c62fec495892f1782157ca4581dd17b5522e5fd8bc118021bfc2af868128ee53046015477a7e202d427c8bc100ee01cc3898ac901724f34059943d87ea40bc38d9034a8270d7c39a53f198022f045f6943d016a01e40398bfb159202e411080b317a23f94277902f07e6100481385d120694c8e26e8bb5a7ae148242ec3a50fd20172264c4e9099113ae33783af0b89045e1d19412816b02d4a458bfb10ba2f6c08b8bfb016a522c275885d17b630045e083d507824c8c38d94c726392176600947710ba4fc4601485da4d61c4c3228bc115921d0c2af836317c6127c28c85210a46150c0a88bb50dc62172a3bcc0127663004190926b0e26191433a8bc115921d0c2d286e306f22e94a3b8be3093e14642918543176a198ca68c407280151de1bc8ba504ae1b8c1b180b30dfe1694205815928ee1e3c3d88807110a0724156846702260eec2e884db09ca1c8aa67c0f5299b04fc08e4851849a186a275c24d0c3d084e428883c83bb2f441e086810816127438585a50dda) (ReplayFast.packedGroup 6 0x5cce0b88f392e63036cb97c44301495cb636f80fd036245fab95c14d2bc710042814c8587ea0f3a118c2250462499409f95e30661228620c87d981b60292118c0ed211603d48bf8231027a5ca2118c23924f60894010822b245a087c2f19271004608c49078e5d1cbe1784b0187d92b8649bc1c982e30b9e03b4845805b00ae03a445092750966041c3bb87f7078e12fc09048a1804608c4907823924f6397472f8225004208ac916821f0bc2580cae1926f0b820c8407680f71142099c2f19271211603d48bf8401190a5ca60b491d0ae4303d40b4917e990b0054006807b0c42514c06a80e30d263ce47f3927308b23212af1c13f2bc603e472e8e5f2e5248b41139721241d5ca6112962cae4b036c051572185e61c5409055e3844a0084af1927b045a5c82af1c2e301da422c02d8057044a03a400d8e5d1cbe5c94b0186f72bc61872b93c0b71fcd5c9617180ed211603d48bf80f7044a005400686c7060204fcb92807b2e4e474406a9385036a3f9ab93c1a124f15c9602d805701d2006caf1c07307ea0ffc20083fb24e249cc93a926f0966041c3bd87f12bc6106420e80a51e715c8e07c80212c060bccae55721843e48b2b8fc1a3033a444407a917eae3b12cc1d8926eae370e541f783b0ae330f741e15717849a01eab8ac1a32e2756f47f3571180fe034c052570f88760292b86c0ed023d5c2e123938eae130ff42ca8504ae0f08ac113926505ea483ab82c08111295c0e07796e6ae03003400a807aadff002c009807aadfb4ec408542f385ee0bcc36f56fb87ba115c23956f980de01cc283485d807e0e4c42e56f785e60822b7ac24d0c395bce04180850ca55bc62e183b2ab870fecae156ef872617441e2407d80fa107404e42c98cda0b22b76c1412ae1516606980a2a8a700c406d807a990b0f8c062841d00fa514c23a4537a8b2321429a853718d95bae29f85330a8231b213fc3d900e61fb4af18419014909d613a862904fd57261fd95c88fb3170418343258ede1f6419256e981ea4c6ab73c14702154d9e039936683e3089c0ec81f08ff3093412285c680031fe43ea800107854ece1f793b2a6e303949b856e5843e007405b56e3805e0f943ea56e185f25a1243fc87f1dbe05b477456df85220a5c06e80a4adbb13146f94ec5909e216a2b9cebd0ae63b12b6dc08727dd5b66746816d1c255af632596bc9c6b36fc71a8e6b05d636f2b6bc0c11b495af614b96cd052933f62fc8cfcad4f16a4b5e96a70746327464cc5f519315af62ff85f7192e0e8c68256b9ad723a8c1f18eb4a8df5af4a378e42adab0bacad056d380fe02da6bdce6b030635eab68c03500620a5ab62c64b0db6169c2d686cb052a0a44b3896c4ad9f1f5439087d706555b362d385ad2b6d5b2e0a38506ad9303440618da4ad8f0fe41da56c586020822aebc5a70b5234b4aeb8d22ad8704ec076810a9b7f5b0c6df82e51b6d5b0e17382e91c6d5b0672482e71b715afe21f80a4ad7b08cc1168e32ad7700bc0168e3aad730fac1f38e9aa88b0764a2256b7ad6e05fc0b68db2ad6f36fc0b48e00ad6b031c0678d8299bb33746714d6f9ade35fc0be8dbe9adf05fc6b756b38026017c05256b185225abe17a96789adf060c6b74dc59b8a39a41148e589b8b08dc1168e449b6337142628db090a31a4c428433b90d61f8c19d56ad853a36bab55c5a70b52347c69485ff1a4d37362598dcc9b8337042598e8ead53050c08856a78b4e16a46858d079a0217d468356a598ee31cc2fb8c70ad4703bc08756a182120184b3856798b4e16b4b3c4d47ad42351c2ff8d4ead4317dc2fc8d48ad3f4d843e1569d80360292b4dc5b31c415a663f88782ad2303349e74cdf8b1238c266ec5a70b52337c2fb8cdc8b0f1b4436c85a90b560f4426f45818b021c6c38e8e748b0339ec38f8ebc8af3160471485791c4d1606b4885870b023ae2b48ceb10afa3abab46d68d2d215a5e3198510ad2b169c2d6824704110b2616486aead27169c2d583b4ad2338942c28e26ad1f21143b7568d8b12162c757568b858609343555689861e374a2bcc5791c4959c60199670ad0f390c6e782e91cf55a160a28110ad075a0c6c3817d1b955a0e0c081851add5a0671a85b31cdd59ce761816f2ce559fe75a869b1cd159f606f848aacf715a46585679848a0822b3bceab1d7613146f75675847a087ab39ce131d8606040c28dcf1b1659c6077808127dd0cde42193cb066d59be28f8d32acdb0ffc35380e5092154ae37b952a8ecb0fd43b253b9a77213caa60d4c108e559ae3fc8834acd319c42e2566787e6140a3b2c2410ec959961ca83b4acc71fc441a56618bce087ab2fc23f043d597606e80a2acb70a8491656599e6e0c5477e565785be09841a256558be207742f456538b9a091c2e2516fa2de3cc40b89076aca319cc14b520ba43a482c18a90f8ac9f0574a8b564d81c603941c5564b9eaa488c1379278ac930374072844cac8f0354a3656458d4a1a7c3294af38ad215545795643881e150c28e53f78dba4fdab20c65104c2098c457563f82324542b0cc3a32c31555e38a9556aacb1ac40f49564ac7b1a34b18552fa86e14bca97563b86f250ca359d4390d631acc31b86b0ac7319ac23f86a8ac6f16944465635827a047ab19c69508c158c61bc8746ac5f1c4c3a1562d8042086ab15c13f0241)))) (q (q (ReplayFast.packedGroup 6 0x44440a58015001a0fcc03d80d508eb3f9c0de92788533422c07a917f053203d48bf814b01b605d493b83c58b22075a02cd08b024e444407a917f00b20a660b88f38815f0ff40574059a11604cc93a812f23a2014402c8125000e49ec00d80150042036ca2983f307f20ff4938926f24e613d445082990fee203c34a847485330e4cb7783c5245a173c10f407d87fe19c4350862080b7006c05b400780b6483c84580070206041403e82991e7205c40c5917f24ee03d407e80fb2222179c27892750b7f16440a5850689e3179c01d802b00ae00840118e5d1cbe12ccb8e926f086e0ed493985af0b7e032c1f486df0ed21e640f885e08533006c00a80db014a025c93a84b3096249bc2219276812f1004118407da3a205a40be917f1e7203d4b8a9110800f422c03e877722225984845807d0eee444402d87791e72062c93b80072e02025c3ba9274812f038c93980bd024e00ec015805707d216149dc84c324f1001e845805b00fa1ddc88887791e72062c93b81270076483c015805701d200840a5814924ea499417e82e9020e1dec3ce809703de5684003922d05324e14938429987be574204bc057012e026c3ea96e307d249bc93984370b262d642788b5c851f0a3c31f82988ef3049c907805701d2006c00a802128a6036c051814904ce499417481070ef61e74ad097468eef005407a917f02d205c48e88f39027a514a03ec07307b20fd41ff840107f649c4939927524de04cc2f3807d2221179e200927507f649bc1fa927107260ffc93983d900e6006c26295cf0fee5c6427ac4592e4d01f60158057003603d48bf81711e7256f40528fe708321de202dd08b0056015c00d801500b6444407a917f00fa13d48e8813d0bce1ddc0b881751e7249dca2980db2b7a029421f973307ea3f9c20c927324de49c43bcc0c510b91dde09e80232b8649bc25984b524ea49dc20087758b22141a2f3ce5d1cbe04cc098927524ca5c8c26b972a89eb422c02d83a9ae42444210bd7131e7101f602d911100460f643c192710ef249bc1f2927509aa0f3a02dc3a924e20fd43bc926f00fa0f941f1927524e649e402d80af8296038cb80407d875249c43bc926f07ea422c093803b0056015c00a8021004602bcaf884f500de02f4a3387750bce085c8e8945301c6035479c92731fce01f41338205040e0b749d145e78036005400680211cba397cb9594b705e60cc227ac00d271e052c8e88217834e49e2057c3a924e21de493783f5211649d425980af0b5e085c2f392650eee16bc25983f5024e03a401187f107561fb43f787e90efe20cc3be95ff079e12fc08d832309e91fc61fa801b004610640528f39083a56fc93947778966049c01d802b00ae005405e805d0fd21fc41d545e7804208142d783f5024e00ec0158057002a179c02e87e9075610643bb87f1acc201bca2980e31e7210749394777803600349c780a502923ce40be91d08bcf0fd400680231cba397c05e938f0292474406380cf1e7249cc14295f32ba656fa10bc0af0b8216bc84583a924e21de493784b3024e00ec01580570036003417182dd040657fc180877b0fe21f541d580bd08324e3c05381491e72031c8e840af875249c43bc926f07ea422c093803b022600ac02b802104120b8c16e95ff0eee1dec3d087d5017a179c9cf83010b9e178c366922d296a03fc10b80af2e89179e010820907ea008c72e8e5f0c3a177c17984a3079d0ea684580230f06179c93a9739098a049c01d802b00ae006c010839309665744aff82e3041216bc1d487ed0fde1fdca238768aba3131401d805700361ddc3bd87f70faa511e1e180bd01625c9a2f3c7830bce422c2008021288e5c0428381d52cc1511e089814d043652d23c1c3db0ef249ba2f3d08b024e00ac2f392750f06131c93c4783aba2100401d805701d20054006811b0f061f5405e9446aba3100401d805701d20534b80972b017a12fca5147798046570a2f3c02100465ce4ae887810ef2049c2f395ff0b5e0b8c10455cf824e00ec02b801b07fe0fec939926f2bea09fc79c4837835e3f9a2f3c4b307265744b4c83a880af015c9328225045658b491642318296514a079c5c30c39015e1189111044a008c2f392712e3e0b8c16e95cf01e6422cb8383052b8649bc02b9275029a1004283970124f2075402dc1a723a1015e1c9805b00ae20dcaff84b30b5e1dec3f883a8ae0f5c7c112802105ee483c113974681e7573cb8f82dd044a008472e8e5f01e60be4b8386df0bc348b42f0821e906f131402d80572bfe12cc3bb877b0efa1fdc3f888372e7a13caae7c0212b9d5d0600d80a2acc7598c279572d829a0cc2b8fc2312222089419881450292422cb30d74323a1573e112927b045a5d1a9c2c5e3043d179eb8f9661211608c48888225001a5d048e88149270a573c2f3922d045a49ec9c780d503763f9a2f3c231222208940108e5d1cbe087c2f3972cacc308940108e5d1cbe05149d883312e0e5984916574184625d0c888571f8462089436686cf2e820cc40378145029203fcb8f91d0ae8f086c916571fae3e5d16a368fe6ae8705f4b8a8f38ae831b343638e5d1cbe0bcc37b920f044e08cc916876524f55cfe1fa83d0ae7b016c112839307860f1c1d285cf08d618741ff9272ae770fec1da5739ab8649bab9bc3f507a55cd610296690411) (ReplayFast.packedGroup 6 0x5da403c83fb040a171a416c82d099d5da62e6965304095d9e42f85d6aecb020405455b585b25d94077935b2b6a0c02bb2c2d92c1a081c03a824502160c02bb1c2c70cda1ababb0c25705ae0844bafc319054a5d763da87d0ac1f1b1cb07541784b6505abadc7490e96342abacd4bd017602241a55757ac56048409d8300aeab0b5c0ac849d26da5412ba9c40f0cd65062ba8cc7701362a22ba7c6fd0e122f4aba6c2af0d615d2e32e86eb0b6d5d26207851ca7f71b7416e93fb0a415d1e20a8026addf12942098518a7df103c9f1439d804a0e74b7749a78b52269c9f75745890e57029bfc48126fd5d0e336973d84ba0a42b9cd7292bf55cce1268620a7bf08449ef972f8bee52623bac6870ad202cc3ba873aaca3127c3b655b78ce65944adb8294ae5300740108160a97f102429794beae4f18dc3638746ae47007412d96deae431eb444e5457890a515ab8fc70d04224f7c2fa9498ae3b0b541a894ecac230b541a79610ae330abc190838699fb17fc67e554f8d12553a08ac03b0229552e394954aaae71ca4ab954198e5250621d2c3e5074921761ed885cad8b18e4b624001807e0002a9ac70f2a6952e639494b8ad3319bcb4c560780de571a3f8c6ed0fe11dfe2b3877eabbf1004aef55818e1a581aa81c70f2b014cc629995028fcf15843f341178de2045a962d2c526615bbe34796eeab9b0f7cae6535387ee4d4a5acc04316b1110621f84408bbb09042ee45e188261782b6ac2272da95b9606b96e4ad1719b4b455479828651e2af6c4012bd954763aa951caa331d2ca8c571587f2140a079c24701e5568612395a0ab97091cae5570982965c22048c41101215bde12296f6ae1b04ecb8655c9848e5722b89c24d2e595bc61fd96f0ad7b18e4b5e55f387ea57cab1bc6812c6d5c3e07b931aac4319a4b1054ad8a7e52b2acfc2432b3d54e62b4953890fb1c1443e485980662162a2cc07f28b15c1e0a195c6accb0fbcb3254e58dee5392934c1df24d149761f7925ca39f00d48e756ef8e225952b71c1a3034e3fea938c2dd24e15b860be909088c7157c23156bf8aba143ab4cc6092c4210dc2e246238c46199454146238cb233dcb4c8cfb0d1a188c613888d84ba22261bc88888c47188c3f1862906b250a45e546238cb233dc32e8cf30caa0b1cb4c8cfb0d1a1aac3048cf5194e17cc312862310be2234b0f8cdaad331d2467c566b81661a241bb85690e7622943da880b055a18cc23356638802141aa1dc249287559861218204abff0ffc353824b0c41573e0a295ceabe3037c05555d187fa140a079c3fb01e5573eb7096fc8adf13042b795cd2cd613caae6c4c108ae0f0aae1c7150bdd551e1029547040d56fe06c946cab670fecad955a18b860822a87c66d0d5953c6085811100365c040fe80a2a9bf037427854dd81c6075aa6cc0df087e5702a26c14b03ad511e0a59478a7471d2469a538583563e429b8c39707614d4e01b80df087601ec00c83b2a63b092c9b85285811e0234329527781be5c3a933d267043d49c616d8026a4df3bf40c5903e9cbf22bc68ac15b004d339e33184090a5e108a5acc13d28990c7e16b831f28860cd21d2d663074922863898740906f1ca4a6c48338c6618b4405885f08c21a542e9480f81ae4d8a3f8c53b29b91fbe20384228fdb504c169950e8fd316ac2d486d90da213643cec3f107a11dee3bd8cb70abe34523bdc5650ab63302154c67d055118d635d8634889714cc29c853f19ce148c1d5840f278a1dec27f8cdb133a506c28e8519094a112c57f806f28da329c942856501663e7c3c1d02f098a409a3bfd3530f2e22a49b944418e4e11040408e572de50a1614284488efb0de4a78444ba83653cc0eb945301c6112a3bdc13d023e1de625385188897112c3bbd4df089d1dd60e28795114d179e36386d50601178600f8023094a057c28f44f581b613c604080a288eb3d740c590ae87d714fc6734091813e097c04843ab8a8214fc63743a9a05e4c9422c931c850b19cc051845284ff1a2c2f440578faa20d427b400780ae444407a917f000e01c400d9279016e06dc7f3421781fa5732083c0bf1e7103a61428652815f115cb8c4057800e01c400d80b708e9001e00380ef01da45fc88880570336474202cc3f300f5015e003814300ae5c04077917f01da444406a883680af001c076911100e603bc8bf801b035e5c9a003c01b21160fac07a917f04fe02bc93a8007096649bc258973324ed001e13f821707d603d48bf800724f602bc93a83ed00b2422c015805701d2006c010877702e205d40398f3924ee1f64ade972f08323f9c93780390faa1da43bd87ef0756041a13fc3eb01ea45fcb94908a842f0fac845877704fe085c939427f875249c41f580f522fe001c93d80af24ea0fb4845801b00420fdc937839302e23ce413f87f709ea13c41e344f5815e49d41d49271098249e21d4c3eb01ea45fc84581710eee3ce4ade83f1075113c62e8974687570eac17185af0b66082490742178196085a1f5d11124f2069c0d981bd23a245fcb238fe6875349cc0628fe68533037cb5f40afa11602bc8e883a92e86422a057d27909e249c414c91110076001c93d80af24e60fac0a58059211600ac02b84c708ae13d41fc926f07260f0c3fb87672bea085e062821689eb0054006807b01aa06f47f344f18532)) (q (ReplayFast.packedGroup 6 0x14fc1b08371259e49142a582112d3161ee373987b0e9256166a68b850cba14fc19182d306be0414ac29412b0fb05240eb587bad2e53549178749163a2a6c1b08371198e535ea6b987981663ff2ac2d585112d61de1639742aa93127caa4587588d210b2b45c24527ba5a2ac38c2110fc21f3c18c5375a6ea2a6ac23c2c7308d61b6010815ead2f61b4b4b987130da0d9cb4b58738ea22c62285c897112221e4a12850ab0e30dac562586fac06048abb3d7671055619e24f852130ce48d2c36d69730da61bc3a8928317d961be16b962f28661b9c29f83592fe661a468c87cd10b661ac584586db0b6610cb4b586b8e0661aac21c2d70e061b9c3a4985f0a7e0d64c3487cd10b6610c6a98b1d30d70844a4c871d0631610e1ac853f0d1653b49e5889d295a1cd454d86550cba0b1cc215869a6a2224caaf8334a8ab21b4a2a9498b0cf103c2a558658a7e618e1ac97f2b0c319a435458418cd26102245c3ff0915617e3a8951ab0bb0844aa7585b8e922fc2c2cc49706b256bab4bd6970e92312ab4bd28329931d44623433dad2e0cf241cc1190ab6055441c94c90a1943be20390eea9631b9ca585857add2138a9f3d3e705594db61208220a6ab18cc317936d26a961561b382d702b25efac29c14303ad6146a198616b09f02043ec584d89d2428aba6c09b0746198442988030f524efc21686670be611a4ba6584b83da0d6c83b58498be60c843915285a50a057ac23c65f2ab64efc0f485f327ba1aaab0ec3a32c3a4efabe6c1592ac65efc3f097cd0a2561160d58ffcb0873534c20c6090d5560fe68e8cc70aca4bb2c1ec689080e2192c1dd7f5107d5de60ac852b26821f949e593ff113a5de2bfac40b2fe960e6163838aaef31cd43139778b06f191c14a5835820a60c2c19c6690b8960c644b881f097160be1d6839eae8f5bbcba38518b05b19b414a582b81663e0aab6d4252ab91ade0ac86b72ad95b9611e96e4b0530384c13c23d059d55b61b5956cb04b194420984152da2009ac11c6453041601e38986de86ab508c1aa41fbb00e07eac10c49f0a41607e9e2864524d54dd66478d4d26ea2e12c0ec03500660c12be1c80310a6168c32f97c3275d5a66b4c8d529fab15747ea567b8ace59ea247c48f0bf932e6c0e85690ac232e2c0ecd350abe331ac0dc40b2735606636684e28943137426d84a107a15c7628c86d30e8d5a7eb4f971cab37054cacd581798765fbc60c5815aba60a52c09c0b30aca40babd4d7a92a25604680a9139034647bac07c3f707710c4e1898878b01b0624783580baefe5952b09c7032c251536292854cb0130fe41dc5365a6ca1fbac03c037006a17320fdc1fb2f6915362a68fd4822f125c08b57c5892a5f12a99c4952a65601623f866b0a86600e207844eafa7080caf397d32ab11f263e4889caf972244a129209092e225c40f889910065f2ac00c0710c395f2ebe597d8af6f113cbdb8450afe70b5c37697f2a7f70b6c9fd57ff8c621b0419a57f3892a5fca983c699260d0e9e2d983a6affb14acaae57798a565de2749c3a30fdd37066e08e92aff70f9402b57f9880e21aabfbc1af20615346331868929a15fd6344886aafe71c3c9b757f1808a011c2f855af8e0656babf7c52b2fd55fb603c821eafd7157c7ea50f5892e43d2bf4c6f7106d589e3899626afcf19bc2e257e5805600bc25d57e38dee552a416c70b0b4a102c2ab83c1105a21a2bf0c06f2d395f7e9d8810eafbb11b43f74875896e208c43a57db893e1b7abecc5292af154c624a9530afaf0ed422951e3a3c605f484f57d58036042abe9c3a1020212eabe8d29d2d0a4292288d4250a215f3e3f085112f9b18bc43c57cb82e212eabe4c11309c55f1e34787110bd55f1627484b8af87094443557c1a8e6544abdfc83d108621e49e5863106795e3e1fc83b0a41314a4bc750f5881614427e5d2091f9606f487a57bd8c7a194414b57bb806a00c414757b5abce5ed42e357b9803e008c0af55338e0254cabdbc47b07695ed61fd83b082cf008c0b355598dee5562bd9c7152519199e04d866704f55ec6203842a814f037405357af85fa0c0412186f7040d5eb68528f5302fa47a2bd5d5132f2a5ea69fe87b0a1df199c43550eb9f8206f48754fc5a1de06f47e257a79f7a439c0de91eaaf4b06240c591e8af47115c1de57a19f8e43c40de9206af3f5b8c9c29132adc7069c0d19008a3bf5b8c8ef90e5037a3eeab71d6e3224e06ac7c7579daf36062481cd03920e206f47b9579b9e5a3b2c0de8efaaf330514ae3579782e6456a420c25d10815e5624b855f0816144abc9c1ab1f194fdeb2093f7069511162818598886710cc2228652ac371bc41d1961b2f1f125cbc7579182fe060c77b578f88121442bc6d6f301495e2e0bf81831dcd5b7eb6f8081052d586eb0d85b8af13037405557878c6e5e163228448872f0e5c1db41fb83f6009abc1d78323a15daebb4976b07614fce00f93f2a2b345640bb8f1caf073ce40b5917e88e7017440c8472af03171c2e583ef072a19bc1d8577f808e0f340134e7781be13c2424ce7710914ace03983d0a2474af489184c725655df62fc8d5caef7023c040844eaef3125c2885777acaa19141cf5775ae3617141fa9652aee704145ca57719a8a335c2ab8d30aedf4eac98d84e2aedb0b7cb94834caca7594c30f85c4aed7) (q (ReplayFast.packedGroup 6 0xfe4bc29638891f43bc2ae848eaaa70934af6550983fa11f430e54c98cda0b1c3288645082a0a54adc9762a9630cbca2b5429a1de1574aa953238cda0b1c3288645082a4c8c14a53898cda4cea9bad3512d2d4cee163828f27ba0a44add9762a6475d8c24380a4a1df1a142ae873a9a9b1a142b1873a85df5a7c37382d705dd3526bb186ab0c22515a68bcc47029a166a658c63d0c8a1aaa647c07100de0cc2623c59b2ba21672140c2810512194a5dac49f28ae01ec358976309f20fd43228bb509b5310e1bd838a98770dec1c34c3188fe1ac260cc2c7071d21be2d2886f2931303642f94988797183c38a868b079617a25f6c321071d2f0623f859c975f0dec1c448758b460e8c43a4b9f84ba589259ec71509b92c260598569202d0c260e3830916120de45cf8ac506c61b9c59e8baf0cc6279259ec1c716121d445f6868d24d62f5c380849506120de45cf8ac504ae0d8c373866b0a7e0d640a989e526de0ce432e866505a20b543f08be914be2cf440f97d29613071cc2d49e58a7e4c8a4a4c3232add1f2ec11926a8f8f055490447c38a5a125c38184e910711e46369873e838f0c243c8837930be25243e3874906121e441bc81c70a8a34d429687c30f9525263a483090f220de40e385451a6a14b45c28323020a0d7cbe847cb8cd25ce437b87cb30821824c0b93b50b8a4ecc2f647cbae722c746a98223042252c23e3c3090f220de4c2f83090f22071c1bc87491a6a125c29686e71a9a197438185a30fda2e14b9c8545163a30345e0866b0f960b1cba197630f8e1aac0fe83ff0b5218723e5cd4d0b465f8c54d47c78cd61ca412e82c7302a5d8a3c8c1c70a7e1e44c46830906c61b9cc2c4791838e542461d41fbb0ae589a0e3c3090f220de4c2f83090f220de43a481c70e060d8c3e181fb09fa347427481190f8e2e1419182d32b1a251a3e3c37921de623c54d47c38e920c241bc8b1d0e060d8c323868b1aa608443e18b8506460b4c4a3958b06311f0e58e8cc701661bdc16c834b2eb2212493482031fb60d8454d41fb838e19a43a483090f220de458e870306c607ec5c2832305a6251c3e387c310be1f2cc3583191aa6083c304952883f7127c1bc89e70b4e1bdc16c941d2712619c2a5815b2dde07ea3c8c30906c6610c3c894c912920c241b1853f06b21d44bf98d1a92930b5cc3394c702a261cc43687e30fc2217c3e7986b0ea2353a4a3c6e730fd1e461849843038e0d8c346926b12921e4412b986505ae1a34184836306b232c4a1447918d1a49ac3738c310a7e125427487912a06209c40e89472c2604145a747918d1a49ac3c88c30928f14fc40e8893096e52b41d094e514d11e462b28c18838f071c3a483090f220de429f985f0cda19ac9ba82d9283a19b43358a9b0152152c99d8c8e8f231b9c18481c70caa18dc1b19843128e19b4335926b075625243c882d706b2095cc4341c78e920c2437381c713ca0de4ac249e5928e0c2437398430e060d8c346926b0a7e25244f28c4330c6345a4f2c53f0cba4c8c32e85a30a7e2d3c61884950fd9252629f8ad730c62c220e3c309038e251c1bc985e928f251cc39489f8f6a227a4a3c30906c61b9c29f8751188e352416b835904ae1974c4341c78e920c240e3837913ce279458e8d4d181a251c27e8d1d09d22524877c361307d303618483630d16354c663972f0bee02cc42d888f109e224c157974b295a07a4ba18a9a928f071c3a4830906f235344f289e7128e252654d825d058e2104bb182950d565d4cc4449478e920c241bc85a3163a52b444c885f2e5e354c58e82530b52127c663868921de4e2464741c7b0861a3493581c68f23310c56b8a692f8a225ca5641c78a7e0c241b186e7038e0d640a997f31a2e568c58441c78d1a0c241b18949128e310c56b8c310232617460697c50f22225ca568a69058e5d8c35583ff18320c440598565038e0e3abe2d3e52e5e5f12c21c74906120d8cc218c4aaa9316a4aa4588f840661dac46cc3b0a8a14fc0b1835902a6467a177c323020a0d4417754b1997249825e0cc8f163a14241d18ec51aa6623468e855b17813b16b978ec52961623634587152caa32e4b8d9314b02f1a2cc2086090e2a4ed494657e384a619942848cc7197260eca44561d8dce5872be7c2d92fc50cf616b815930aa5f3c19e55098ea21d246238c4b0a121c0cb0f8c3109d2156ca84882727fa605ac45c0f70245346633686aa99631f843e787e310be1ed45848cb12a2661ac1578d18b1130ffcb3e5887b1060cd2c42c3572a2a620ea118734b1031a2cc20585d89d20e8c3f8882110a652c4be2d4c718895a5e0a8886c9a33610468c430986125a5cbe2875128162fb2ab6c52b295a0554ab68890af8b0c24c2d56138dce5f12184d69727b60c229d1c3710b4a6172743c2492751372603782ce90930b6418280ef2c190c2638196970dce4e8c28484970e9214ac2a28309170a0c8c169810506be0bbc3e1961310925a146e44311865e0cb4a1c807b09061aba184d4d51536595c1b094ad259e3a1c44b887906120c4494e924d065a086ac3fc32305a60d7cac15699820a43229d1d3a32d2e1b9cb4c8749170a2c741af810506460b4c17787c5112e52b454d935d2d460dc484e587b85c2056c1a35699b0f65a5ca6a82d90dee0d1c0ad960d24d21d2458e8a9b30be) (ReplayFast.packedGroup 6 0x60f408181cf05620f8ca204cfd8d160e3c0ea81d327ee571c17e92690bd617c4308938e98b3150cba9935898af1bdc58f8ada989f195433186af08fe3252614c7d905292b66015802f097911763a48c4f18520d8c58f8ad90dee1b3c6ae8bf9042214fc3a88d6118ae34e4a0e845d1542210412e866d058e0a4414a8ccd297a0bdc9c180b3071e3f8c3a987d90a860c2222ec2110d061bfc2d2866504a652b444c87b510be21ac15685d708ba333262bc6f7163e357456c8c4f17f2084429f87511ac2169428487c32e7234941118c571542199412994ad11325fd46664c578dee1b34363884104ba19b41638291052a0bdc040838f02c203d462b85450b22137262bcccd297a02cc7f14c29989e2c7c56c86f729aa595c61482230e922fe45508c5384220dc41b0924498532c7c37b8c28989f2c7c37b874915b5313615793e0988b1d4c1844c33ae761ac2614c7491ab92c7e363873f0dee1a34a968751163d306eb6182fc981f0de4abe922e95b31bdc3a48b230d8e1bdc3a88ad89747150c9ac4b1f989e071c5fa4ad9958e2c7c0e3874106f22b625a8d7530a952b6e5fc81c718a529b633d867d15f1220e67f8d0b0bee341243bccfd1a0d209ec2a8512903b1b3436385190c8a1d1a2e2cf9f28fa4e748a3869b22311026c2e8adb10ee313433484090a4630a43768c0f186612545368c5918ae1c042748ba32a06209c40a881d11064a04b0984b70d8e1b5408083a10b8a17cc309872306420c8c9cf8b5095b72b6c6198c0fac3e3164536c74918ad21de6148c570e923164b0f868d18662e8c24a88772ec629b46078adb2a69303e6148827112652b243bcc5718521d2462c8753188a587c61984e90b5e10242c7847f090a306c60783b90aca0e8c98944cb91224cfcac444099852315c3a8874918aa3164b0f8c331746125438084e9023221dc20484cb15b7159460d48778a7e30a2204c827103a315c3a88c550e9231645d1961f1866046461484e9092a1bb4b0984b702020e842048c4d1bd21d4462a8669102a220c4138c290e923164b0f8c3309d21c0424a86ed10ee618c1688b510dee0c04c2485c4881330a43768c570e9231643a98c450ea23154b0f8c3309d21254413881d096e0e8441588530d1a168c32e961d181e11fc3358adb2ec6112460d8a6d080a4e6a135c26b0855045e9c5883f100610241d1865f2ad6045a303d68f0c0d2036043880cb1070fcc1e9587f823202cc7ce5873810e057ac38c2c730595c5e1ff9716b0c70b4c37a8876b0bb315c3a88c54b0b708f40f1821ab0b3202c2335445844e5112c21c143021160fe170834cafd3046488f57a581525d94131834a8adf006c037810c87bf0f7c2b7576d893a155c2fe56f7a9be1ac2abcc5312af156be33595aead17102443542c385865a2aaadc6f12ab50e9e1f383a6aaf705f4bd2556784c25db26a6c7071a9955263939548a77f169cbf453438de255ea64bc6f1277d1986330956683c30784b7b47ed8dde1fb263dc0710c412b9e33586aa85df17dc6b041c78dce14fc1ac98430dce071c3a882ef18f614fc1ac94c705ae2b9c941836330d25fcc3e6885b18fa61ac5724ae798fe60fc5734c7b85de31ec373962f24d614fc1b186453042054464b866306b23adec419504992f0bbcb1783632c3e531c3a881c7192e2b9c1ac985885df0d6429f86e730863adcaec8749038e14fc37393432c4e0bba75bc3590e92071c29f86e730860d6464a865d1d6d52c616394b0abb31d240e3853f0ea21b9caec8c9ea9435284903907103163cb2177c1c70e920bbc5af58598e0651ecc2087e30e3a3032c20c2d730e251eac11c6370c7a321e39f86d30a3131ee0e386e70ea25bacc209823190e587c1ac984330b231ea643d5d9190d610e3318eb6b04761040e396eb0dce1d2464595d98cc60d6475bc7351d6e22429e8c25727a251eaa58c38f0d5e0cb4a585343b02e29e243cc6450a31189616b84950232608a285c4970a56142c39a86250c4e21e441e9342a6f758e41844eb7a6c253b2177c36705dd124e23f844f08a65764206973b2c71084e1098722838f124c3a981c6951b07440a9855310da4dec9bc44938dce1c0c3a89843308214fc1ac8eb709260d9cc0b97f3151a5f8c68855af88fe1aba249c6e70eda124c36995432b5d3ade16b96512c3e49ac75b8b13298e32f433a862906ca34ec059986904221ec41565857881e590c2a1868d08fe19acbbd844f0d5e5d8cb2e5843b086150c29f835930ad61661b397f2b0af0ccc1b3837b259d610e199816306ce054c1ac837b233161063738703092e14acadc583f86ca5fcabe0c2572f8251ea75bd6512c3e32f458994c706ce095ca3d8d3b04221d7a6f4ceb729fe37a2c11c6c50635605e3329884abdb01dcaf65815a4d25e02bfcc1e304455f8e23f97d38d1a5d8abe8c243071d5f162fc85f717115e162d4868b0d5a5bcc163965cad3f02cc2a98fc8ad2f0954ba65627858e5394101960b27ba21ec12f92772ec511ae1d1846aac4b18242e447c98f92251a9b2c40726c911ae23587eeabdb01bc24654ed85ae0d9ca7653e784224f9cb974867880e219aaddc7250e261b7c27193ab0282580c08e55b986ce0cf2a3dc2d728f5568e3178512ab1b0e541d9558b82fe4112ac2c6632ff155be343825710d543be335847f0802))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c66281cb0ee94d96081865d1bd2343c29f86e10e6a2264401885304d210641d1934303d23d34555974d01364da27a6c25d1e993f06259909c9e9b19b4b6f88409d6f095cbfa4de984d235f636392809a4b19b4a584455a91220fc405852b081602cc3448455019e5f0c23383dd08f1341ea44852b295d339ebdf85129837116c7e04b23892e0e8c29484ba93cb19b49ee86ae92ab0d641b48eb690d75d9c267426984d21d2c669895510d63504081865d2eb61b8436786cd0d8e2cac4f28c5b1802507429f8373017654e42b480b31146229c4498795295a1cd4553884102a21dd40e4817f0226046469684dd2e063e0a4f2c26902061974bad86e106da27924aac2690e961c24600486b84d25d6c13481030dc21974295886b12aa1574673948892ab2554134486b8206197413485a310d625563a58cd290d714ac24b855d0d0a102ca44883f0e9621ac62d8251245e0d8c05a8709091d09a61348cab1646040c32e86e115ee25541b1837913ca307a4aac6c70e862c8a134cd0704d235f462d42699a0e040c1348b230dee1b346928d7d185a25543b68755189125564aa8951016619ec32e85a305c630fcbf7840b0abe115441f869510a65fd49cd974b04a229c40f486730522058c9ce815518363edc1b198509afb1df45914d258efa2b7a683c1030cba1b846f48d071afa2cac6be82690d9a1d546924de9960635f6081865d04d2168c36682571afa34e43aa8bd319f20b5c3b68cef2fea1f8cab14d399a72040a6bec36b0206197437089e51a1534e61b5865d0dc2279269bd83b2fdd349658d876d1629341e29597ef19cf4ffc44d83590e6932565908b2a98af04649be4269964609a463b81030b461b846558b03189e54b46164c4f8a8253425dac0e5091921a62ad94368c4b531c6a842698a7e2c8c4348625020619741348cbf191211b41d187ef10021fd464b85f5298e34f2134cb230d8e21a4081865d0dc21b3439f8743298e18dc32386450cea0d8c2908bb504d22ba44f2952d182509a632e85a3074611b4bee93651002200c3fa88992686325c39a81e90bea09a4b6f8aa2976b1b1c3a18363020619743708af713ca313a434c1030cba2c8c3638c9d0a760e8c434889910a6200c669840708561cfc31b864701364ebc55348698a76040c32e86e10e6a0d64a968c5a8c4b040c32e8b230dc2125c2958625193a0e8c434883f107a4ffc401881f11365f6425d81890e6921a6bf78cd28c4b040c5da865d0b4620fc9ff885310061894633867b08162ba4434825304ae29dca708c12976b040c36397ef18ce2ed4627c74306f2307a591c1031a1e2c8c6a282e3165e30141b88d6b1452289466b8c1b82aa19f4bf7855f016620fc421956d08aa214c3da87970d2a1a6c238846f038a5d2c15581cd28892c8e6878b2318be306c29f8a2b144e54746ac85432ca21ee4698923d165e301466b94bd30fd306e5918c5f020635ac32b8d0f194214ec1d18c4f10aa201460d4c4f965e1b1c60283710cfa343c0818ca12686325c0f485f30bea1a5c6b48c4f0ffe200c3d78899295a2aac12e88412dbe18dc2f5820f055602cc66b4c4f9a1e040c1d1853b0cae306ebee8cd6976b0564904883f10a6200c3124b23820635ac32b8d0f0dc22cbc590c36b13c92c7e29d8c9728ca1cd2312c3a3192e1a54673410382061bdc68086e10d8e18946af86590e96358c59087432a5a0d8c4f28c508c4b040c37b8d010c4a0d8c58f837916422fdc6b187091646228c44994ad153e0974420866d058e0a440a88ccb05ee512c3ba4b23aa72332a58fc6f70206340431283630dc21b1c628853f02a60d6466592811ac61f9c451953917ed1f9e9a888932abe0ce21aad4ad02a60d52312c1030dee1b1c3a08d630e9a352c3f38d371a021b843678625058e0b345908a9f06ee2c8c628941d163e02dc7fe80b319952c8e33289e5164118964fb89f907160e1c0ea81d306420cb403d945717ee14fc35883750e12183c6ad85a516463144c0b8625153e2ed46914b239ab62fdc58f8b2129ea52523f3c6f70206340424b852b1646358c60d85610fce55b454f47e7a9aa31443f38bf698371bdc0818b231ac634042958ccb06c6125c247870917ed2c8e37b810319961bdc0818d010d8e2c8c9408d5e964719ec59097ef0abe02cc41f84550f6a1a6c59087432a5a0d8cad28c50963f53541b08a9e8207040c37b8b1f0e92340a58fc1030dee1b1c3a8928119fd040e3a4810294030fd4123862093f7533460d4667881e148222ec34128325b7c0fb93f882071b1c37b845d18ae1d4458f8d610d161b3c08194d5068e2a843338d39295a2244a1297ef1999199ea6a8aa1245e098cb2b8b2313fa61ec5fc980b06e20d84692923d2c45040e37b845d163e315c59187511ac21a2c50089fd0ea60c243668103055e0b1c550825313f6316464a8361295a5c8433349fb8dee2c7c59187511ac2040c1638aa104a60abc1b18d3913f633324ffc6a30ca527eebd497ee82071b1c37b845d163e315c59187511ac21a2c3a98309020634e4b9c9655077633342af97ef01660ac641f880b2aa9040e37b8d610d16313c5918a0113f627fc4fe86cf0d9a1b2c36486c718b2325467e82f905e60cb4197837f2e86515c55097a50d620d84a568253013658544488ee91e423ce46be8f4f1e9a) (ReplayFast.packedGroup 6 0x21f463c979518d130ce43e963b18d221f4b1d94d514f22c8c1b0922f29ae2baa591c36310fa50cc5758371177121f63a4819083ef07dc7a6484b8bee21f23c9c20f18991e362b0856719b11e1e27783088ec3214c64b475d8d1658e20cac68b2f6617a410781948b1b19b422e454d9822594461a446b8d9a1b1c26c44378d1619b4bdd8d4884f7537c619426babaa09a6339844884a319b408186e1058e4df4ba28294832b0eecb35419184a21d341358de904a2064466b819515562244134866d058e505c597878d0c8e1a2c9ee82951ad20bec0fe95bd043e301410883710aa602cc7ed8f7502e609ea135cde9020619741288d0f03222264401853519ae11ac650819515562244a12854d1a8a1b2c597936127de317c1ac947b180906466f48cd71bd20654555826904a2040c32e8d0f058e14d437087350cda0d6462f94d510820974ba18b2f06c6054414a81e90166024c0e88553038a1e4c3c7879710a61e1c425937d0b7206442348436832b37a468794ad1bd2094444894251a1e06543ae8d44832b06546f4826b19421b343334437896616320cac4370742226c3c48761112250941348de904d6328433582511a1e14d40a88b231a8a103c1b081d1032606542598093089a335c23485530b192c8e687875d8a9a335a21bcde90dc2343c128889910a6040c32e85b50be62244a12826904d6328433586cf0d9a335c597854d1a8a154c059875d02a24d641b0815318be5d641a58fff0c8e10dc354475d9bd209443ae8c0486730dac19c475d8f1a0dc413dc1d1038909ae6f48d0f02060e8c12885350cba09a43708361295a2ba43ae8899100609aa08bc54f022d09466f4825104f62c8c5554ae98a7652b4574889884f737a41288d0f020609ec65083a30a7609a432e86e10cda0b1c9b488550fea335c4028897080e10ac39a83590126512c62f4b239bd20944687827b194214ec13481030dc20d84a56936511325a5c62f427b9bd209446ac82691a1e040c32e86e10cd611fc66b827b15560b1cbb1937d0d622794322868b109a03cca12853f08925fac2a18d4484f709446f48d59165e335c68781030cba1b3c13d8c5f2eb202cc1b08c050dc21b342db8d452ca22e8c698923d02323e422dbc55f1a0d09ee1288de9165e34e468742518b6e09ec61d8b230d9a094462c876d0ac232fa62ccaf70d0e4dcc5e1425184a2353462c96512a722f7262cc685292e040c32e86e10e122f94384855d2e9e29941b08d0684a33f5462c853304a13f561b182690cd6150c23f86cd1746103c22784490dee3f54b7b97b92e753f56335854308fe2e8cbbd840f089e48bcb2e86472b5d316658a837317c909461b18685020619742d186e10d9e102c2ae825118b20db45818a3f06ae341a62ccc2d14e22b7c7ea825330750946917834704a205449ea4c3b8b6e09ec591826908fe19ac081865d0dc21b3c36686c7058e5d8ca1b86b126fa2794bdd86470c8a1a2c0ea81d3109a0bdc17d81fd052a03cc9cf938f284a0e1c04f828508020d8c291854309b230ec57b8ccf197e1584a554c3b9a9a338c7ea8d12964709ec53eccc52a722fba2dbc1030cba09a437085b719f2323429d83a314fa0b1c5918b1f0e6a17cc44c885310064d0c0f4887b27ba024cc3a950e964716dc1348a7d058e19b41ac8c4910820974ba1829505ee570406d838e94fb16dc54c8cf9020632341d1853b0cba1bdc37086cd0a960d84a56809b1ea64b64be59765072e59ba2dbc27b0b6e2f4ca9c8caa8b6f09ec081865d0dc216dc410883f113252b462c873514fa30ec53b8a95164605cc9044c3b9bd209a433682c7286e4cec0ea82f7295e210461d54af82c65704a25c25d052929f613486cd14fa19b416394372992075429095c1052a191cbb185930a3150de37b86cd0d961b24363866d058e5eec1c782f3065a0cbc4f293dd28ae121435597f10c394f1e2a485968b6f09ec2db53af95960da456f45b79006214c081865d04d21b8462c85b707464d0c9d7826b15d14ebe370810304d2214c9b48a7d94fa4e2ea9c8a64a6d319b4c23426b8c6609aa991c0dd2b812ba61b0974c95470e8c32e95792f961cd40bb81892412503c59145b795d22edc343870906e61cec2b48c6684f7229445193691126214c081865d04d21bdc37085b70e6a148c5518c590cd611fc24980930a7e19ac3d488530b462a246558b032736094c202827b08920abc1d093c70d61316629f854118ed2a8e081865d04d21b84551847f26f92a8e13485230d9a5bac99185188b6f1ccc55188530206197413486e118b219b416397bb26fa4cec0f482f703fa16dc1c785f303a61aaca2b86472d660a5262cc8030206197462c836114ee0e8c51f8a650e120dcc53e8407085605dc0c187749547214c081865d04d21b8423f8aa326fa31661b08a88954709a423f866b27fa217c42981030cba1bdc37086cf26fa4ebc166836106b229c4551864706964e2c278854309252a8e370810304d2197423f937d14ca28fc46588cf0cd61b3435485f329322a8c30794390622074c1c48c5927154ebe32e885308fe4df433595af0d6219142f985b5074211242a18361271729f454a855d29114df6163956513c94da645188930206197413486e119f214fca56873515320d641638c4916365d0c42094d517de0bdc0a883630e12)) (q (ReplayFast.packedGroup 6 0x1b2467284fb255a16cc90c46c98a1256a42ad94cb10d112de4d98cad0a12157c3648485090e12dc9ca859525791b2635983f3278d12de242848728724e541c743978746125c297871b096e20844018aa2854f19742fb8c9b1a1214a424b83a30e3612dc410881f10a6200c44b934326d20e5cbec41f7820606442fb887d03ee33f408181910bee21f40fb8cd1020606442fb887d039e07dc64d8d090a760e8c5098a111a7e19742f986f70dc2101c38e871b07720a9c9e28d2b0fe2208440f88531006225c9a1936908560e5e39a827315490a9e31e8645072e1aa435592af090a0cbca1c41f7839e040c43e85a30dc2094461d82a70a7607dc3648c41162e534466046c998760a9c0fb81cf04a2040c36385f3251a083c32e887d0b461b3c5f39269162e33044e983712a9e094c54b866d26ed07de0fb81cf04a214ec08183a30dee1b1c34585f30bd25994bf8928d10fa0644366871d0e361b241dc8519255e4c4431e8651047e053435492d928ae5b44a2746c983ee040c32e887d0dc230845908af883ef1b340fb86cf0a4219441a541f7839e09440ad81f70d9218f4366810310fa1b8428c83b915f229fc1298ae88773064438d871d020617fc59183b88ebb026c53f46c9839e056c0fb86f70d8e17cc94691cf04a214ec08183a30d1617a4b3286cf0d921d749d3985b0d551d760ad8517294a27ec89f81bd2eb240820fbc6c70d165fc4365866d272e07dcc12445d88ba5352153c87d195a21f4363868b0be64a3410781cf04a2040c32e85a3080e1d7435582af058e2c14545868904a60a9a3aec1cf04a2101c43e81030cba168c370866d151615041b0873511324e6c58241cf820606442fb85f310fa31140e78a2119e234fc345875c9443073c08181910bee17cc43e8a211a121a2c6194d39ac9234e262cc651089130ceb1c8c329443073c081865d032217dc2f9887d0b4614ac510868b19a22ca42058753061211fc35882c7154a4e6c41f97ea9443073c0c885f30ebb1d4c9bd41cf988a040c0c885ff10fa34346a1852b19aa5fac0c881030bfe21f42fb8d670be61b1c0e78c451a8633543ae85eb081619742d1883f165a3adc9cd8c5d155219cc438973904351d760c881030bfe21f4686852b0d9e191c5968c032bb23174917834b06c6054487a80b30abe53e20e7c1cf187511563da93e0839f17cc62c875d0ad631140c881030c0617fc300887d1a1a350c50e8a21165a3524554867319aa07340e7855f28ce204c22a4d4990fa064408185ff165a31146a182530322040c2ff887d1a1a19742d18b2d1a6e335269cc6cb0d92194c22696f30506028a62ccc45020606442fb85ff10fa1b846b38d3f1a1211fc2958c592fd6334262cc65d0b4620fc429937d19a22a94c0d8b28988b0644081887d0bee311462c8cfd8ea6354a645cc03189b071c62e4c4583221b1c2f98c450bd21a2c6264c598d9a1db2622cc4503223136366876d30bd311637b9665081e17cc364866b188a5e142264c4588fe30ee43e8191188a30ce3a98cfa98370df41a24b238a4610640c886f709ca602460d871d1645306e20381030746197c37087351132225c401881f186610aa591c5910b1e040c29184070746197c60d880108563a4c0c4817703062c8a60dc10307461064370881f097a30cc0bf8f2523e647dcb888c1a8773040c0c885f70be6148c1d1865f08321b841dc84690b263a4c4008803103e226425e87f10e6a09fc61d43b9820606442fb85f30a46101c1d1865f08321b841dc87351132225c401881f085630cc3f8827e8773148c20381030746197c20c83b90856200440f87f104fe4c347af9711203e116c9894c3b82fe47d21dcc52302060e8c32f84190dee1b840c48177030612f441088031d262c8cb3283b70772008c03b810b2172115c86344ab8322148c20381030746197c3708c97163e2154402882308560624b0984bd0e3e1394081865f192e21544028e9308d2101c1d1842b2fba106443e86f7095606240bb8183164659941db9615077211ac01180771a5e042c35890730706426a591c6cb0d921b1c59195cf23b65c1c8c64b23a0d2414c85a845b2c8e3df2255c1030cbe1b8458f42f98dc2040c1d1865f192e21544028e93080e10ac41184190dee30ecb0a84ab05f22c8c25d44ab8dc2040c64b885510460e8c59184bc85f3064438f84ab255e0be48594c3ba62e59941db83b92642007c0398459016e40ca619c53b02061974370819118661fd444b873507461c6c0c484bc9867040c1d181910dc2325c38d84bd1866062496b4c3382060e8c6198591020206248f14c3382060e8c591c18925b109fe43e86f70d9a59941cb83b707724cd4363846b1a5e09fc69549798aa63302128d4c710fa31e41288977982a040c32e86e105e72c84575425190fa1b1c12882f30d1e58c2179c53f18f1094643e963b05e609444208a79191615241b08155233d0bce43e963b04a225dc4bc93f684a321f4b1d8251191630cc63c8b23032230eca56836111321ed43a88c9f188a099cbb2887d15d6094c4bb89790d9a1b2c36486c718d252f405995131da60abc1378cfd05e63f3a61dc97712f229e42c68751193d1636345858c84a330cc1a081512c7621f463c81030cba06442d18c3b107e214c3a987510612327c1288aeb14f2094cbfa8c689877) (q (ReplayFast.packedGroup 6 0x20ac42f81c70142040c363845d15ba1cfcb97868f0811153605086c703221d4494080b489931b1c3a144b784ba4e1a255c55f282107be0f782f90142064436387510efa12ac0e3928117b512ae9408c3483df07bc17c80a10322040c3a987510612587ca6380f3016a071c60e8c552e5e3b1442d854d27fa5fbc61e41ef85f202840c886c703de1d44b0f8ac92a5a071c56e41ef8ea22c2c56181c72c7a2b4a001c22f05721ef43cd9467000607ba235c03d288911766be80a0884717dcb1b43bf893a056428942f981421b1c94082f88773055408ac1150a250be60c882f90ea22c0217cc19105f21d44654439782a61504a0a42f981421b1caa180f303220be43a88c2a85f302cc34480a1020619740c885a304ae531c1cb82f905f7157c17d43978d8e028439f86450206197437086cd0a321484291815128290bee0ac840b1d6e1f8c41f82f385e6558a17ccceb27ce2f2217bc5a30cbe219ca5342f38d86144a153c15908164de43c793fd26a2144c36193bc84f70d04b20425188ba21020fbc75119d904564218797039103ce3be80a190fa064437b86cf0d8e045412882a718f21d443a98d0d19f632b458280a117aa03cc291854319e207dcb9c840b02aa157c1cb850f1a12303441f40f38cd603ca050c25110fa06443a88d0d054e31e43a98cfb160a32b433581030cba168c37b86e10d9a30bc1798cf10a86124c050827a85e71a24299840b28010a9e128887d05e606443a98cfb054e106417b83b915150bde43e82510a822c14081865d0b461b8412983610e6a2244c1e8cac85e721f41288c2f10fa0944081865d0dc215041ac873511224d84a768bd4854f21f4128819104ff1d446864251822a21f40c8875104fe094429d82f919aa1b840c8810304a20e8c29d8115192e21544119531100a09fc17c865d10fa32dc1538aa319810a9e9e284050c8a10ac21184692ec61d72128c27f03221d4408a887d0dee0bcc3998251193e0d641b08c5d155219cc12e94d510820bdc14b82a705210bde43e81910ea21d4c184811502061b3417b82fb17f61db46a197eb19a90a9e160828706fa0bf4ae38077028e1884997871f2585094613f81910ea60c2437b86cf04a219ac15380f38926028407994df2cba020c1a540f388fe19acad786b10c8e1914345834b089213c41fd9800814311fc16389e52ec6027c05086b10c8a1a2c079828484a30bcc39981910ea60c2443e8359182a09441dcc25d108219b41639437052a0754ae042f38206197443e86e107720efc23582f3182911ae08181150cba1b841dc83bf0a7e1cd444c88532e9607a47a68250877f09fc0c8875306121bdc335847f092656f4153846b0a7e07dc972900725be11641df446b83221d4c18481030cba045437081db074216d43fa88970eb10a9e0c88753061211fc13f887d02061bdc37086cd054e17840ed827b2e760b1c35842a78a7e0a9a13dc66b092611fc2f08ba304f6076a1dcc1910ea221f464f81910ea221f4081865d0dc21d4c18486cd0eda350c2db8cd484a321f41288aea84ff09fc43e846b077225da235c6e10322040c1d18523022a325c42a88232a62197458f83b904fe1d4c184875110fa12ac1ac8c5d12b230e433682c7286e4cec0ea81d30b22164c0fe846b271e1ac2255c65d163e0d6464b87f5112e52b453943b984fe148c0c8875306121d4443e86cf077250742558c9f15d6094433682c704ba30a4a1b44ab83221d4443e84b70956335225bc19107721b8408181150cba2c7c13f887d09562be45e2898f13220d8476293f714fe33442c694d48957045425543b984fe1522128c87d17720dc4081865d022a21f40c886e104a229e464d82530d065cbc108885b10c2213c44987632e961cd413682a484ff148c0c8875306121d44081865d10fa1b8436686c70a8609fc6a18cd50b6e5fac2af815506b20d844218c5d15521e5ca6a8b2d016a0d8c12c80b30f8607241dd97c91a5d09fe0c887530612150c23f852304fe1b84081887d054e0efc32e86c707722c5c34480b317ce5ce41b883971a7e5cbc9f3885b04a6213c9be8a96877f1b840c8887d020619743638af9178a5ce41cb8cd12e5e216c427889326fa52b453f43b98dc2064443e81030cba1d4c18485430a460a9c13f847f022a1b1cbf5883f27fe5ce4429885f11364df41cb94ad1482299ca4c8aa4872f1a2cb2a42a788fe19741538c41184216dcbf58361107e29cc158c85326f909fe0c887530612040c32e887d0dc20eec0fb827f054f2c841ac8b170b6e2be213fcc2115c2310412cc0b32fd6157c15841f78dee599423f866b0d9e5ce40fb82592b5e34e43288411245e0d2c0b0837d01de5eba12cc6470d1657f41a593f3256613c20fbd763058e210434586b127e65cfa0edc66b08fe073e2078543089104560fb887d0322040c2ff86e1039e327c686853b0746287432e86030c02168c38c871b165a09fc69784950fe221d4410881b10a6200c9a181db19aa20542038565307a1fbc21584c92a66096406583bf022909fe0fb887d0322040c2ff85f30bee3434596951b0dc2073c64f83971a8614ec1d184bf04fe33541dc80b3246a52f481041f7839e17cc43e819102061bdc37086c703ee0a9c345928d2fe217a412883bb2cca0e5c4d987530e321c7438d8cfb096e074c1978d25239e) (ReplayFast.packedGroup 6 0x6084bdc81fb07a201dc1f993e890fb0de49ed887d2c5e30d243ec56518391dd61bb877490eb0294055866d2de5016602380588ceb0dd41bb8aca863319d4364831918b5219e9678f5b031242b2054c0a90aa6334a40dd40d2eba0ab2403c2d718ad07ee389849f03f51b265958cd301522a346004675aa3a02a2316d2d9214a12cc97540a998020aac38481cd015235042b08b2b2b12228c9fe86c9039a02a46a082ab0ac25ff468542ab99a6201c62d81cd1ad630041b380a91a8205641558d2d24d62caca63867504ae02cc4368d65113e1f8a289c7b505590aae0e680a91a82157c205880718b630040ac849d0a26210c9e5886d16550a8e155862d05451b260e680a90d910a9634182a4902b5584a0941998cca0d8439a40a98152150c64e86632a22342c0cc8c9518b506660cc88079ad60c661bc8318833302a42a18c012a22342c64e85231436285c39b953b03322a9c12e93f702a2201c5c982b106be178408282d3112e226c85387c50f120bc40cb819303d2024c0d5828f25723de2403c0a9142e286c2918543193a342c39b8c012a76066455393f70cc6028442481e90406357caad884d267e54e4669419986c252b404d88991122226c3d4933f0f1206640808105172602849ad8b2b03d2094c9a74199832e06640d09589165507be1b497f28153201c6b58815015248d428d9643094e342c64e853b10e902a64038d6b102a286c43e8c9d0a82219c9e2863d0c8a1054054881b03de4bc41af8b929037206c62d4867900e35ac43e88671a1502a664e80a9154d219e64e8541102a219c62d815b10e921f64038d6b102a59443b680fd1a1614fc43acd2d1802048cb1f48678a7e206e1ac92f0902b15a466940a9813602a47b64807900e334c322873f303e531c3698d2d1aca442428d8c01078248f42b281192285201eb7793c50a3a34b4a638cd31aca0f5c1e08b2b19a652f449b47f186ce5432233c40b2eda51a423347ef991e0e323cdc17d1e951e5605b946d2a2d1df60ce90168dc31d340e64319a86635943a287431656191433a86d50da61bec3898c0119a634b410885d710b6218444987630fa60c6462d952d29b62e4c55395250a66148c28c8d4086330d9416b93e12e320c62364c1551a8119867ac85711eb918961f883d2880b0b543779886839b2fbc0e68c4902a6101458d460182320c7a2ebc70b0c0110160e68c4904ae175c43687e327961ed445484051ab233140598689055a084431246298e1a6102287c55f0a1d189e12b951328e64d02216c6bf0d6a1aec360936e8673095c19c4425885a189c21245e98b52169c30e439b9132214c33043958be217ac1cd8c84854b0d94a3d821128e60a920e6c9e313be073454c85d70dc257ec58d8bef0bd235641bc834705b218a45c1839506ba1b223b8c24d066117a653e88a3112617a23aec0a124d2086c11f82fe8bd307342f48a988e77091c1034395abf60d1c1a486cf0daa0b8431f864704c65da4b2a8395004d1b8637083791ab21cec58d8cc5297a1d662b480b320111cee0e6836115311c66050960c8dc3073454c83610bae2c6c66294bd30f11b266a88223292918a66a596570bae073454c8b8304160d740f6921c8c0707b471c46018d024f622f4d4ad19f1175e58d837117dd14c620596be8563043cb519596839b2fbc2eb85e91a6605542998bef0562352c0e68b8304ba14c46aa82c70c02356438485613102354433f873b11464ff4449850f0c4e504a300c68d111114c6299865928262244a1285308bd307345c1835f17de17a46aa85d70e9635641bc964f163602ecc3c8cc48bd30ac46a585a70bd2356434687df27de53222f4c2b11a96169c6628bef039a2e0c1ba86852a72229445187b51126178464693ef0d162c6c6a880b304220ab431494130a7e33e22f0c5410cc6504a298c53302aa17a4287840b19890ac65f785e11ab20ac4646865f039a2e0c2a085312825178615885e08bd3157c66245e186f2536c36a963d17de07345c1835f191a3554662848908da4b2c2ebc37116350ac62d781cd1706097439489e313be33e408285d70d9e1b5436d82df286a5f7cadb93e305623564b1e868f1aaa354430b835f0bea42a2158c1cd17060414379865d06be14fc39a90a52a32226421f82b08baf07345c18cf90de609741a283791ab22fbc32e835f0a7e1cd4298c891267e1016a9c8cc484a3210416c95592f3252420e6c1cd29aa546420242378102009a0e6c1cd13c619b44ef823704a234cc646853110820974b6f82031a9605440f4865f2c3633e20e6c68d1ab21a2c6a88705198a2c6c42081510ad202ccac488a510be2fbc10881cd293108dea6a8237080b0de46ac4237846e1c245f74237a9aa21044f189df2ea634cc3368533046e16a42d382c72ec65d0ca8486aa846f535442089e313be5d4c699836302a24f8c6628405285107363439589114a217c2eb83e10be6229c3ca87b506ee27844ee9337038a0ab411b81cd04a65a4454c93a12a56352a2dac7272fb5163634083c10b4a1dc49a293e5100e58ccb1b454d8a5a5a6222ec0a105b26074aab42f98be228042f541ef81420b64c0e8250832318249f898150bd5040e85184b525ad03ce12b81592f55028605086c705f206443a8854d038e03cc9408c0f183903ce07981ef05f215940c881192a66)))) (q (q (ReplayFast.packedGroup 6 0x53acb6196711bba374c0c18d70855716a42d682230c961b6c72583811c920d2c70b92b91b2e068c6eb817f2d8636e213bc2ef0b5216b411182770555213e17196a12d81180e2d485a71aba192c36d85ad245e536c5c88aa50416180a26ace6b1d1a1c7c64e84011d090bbe2d482ef076e071c67e42ef8b5216b4111833305570dec725427788120844570405d80ba0bbc746827705560e0c5d18e30855701741778e8d0c7209dc27283210c82192c2d385a90d5639a450e832d129e0aac14881e909aa358418c86eb2e96213c4428c032a7e1c8a26ac6390c960a440a686d10db259fc5c983fd0b1e135424d8d168557169c2d682071c8609b41558aa8943b01741778e691d1a352472c86390c9616a4b3c8e43052209b45528a6704222902177c05d0c8218e450e86ab05dd287650e824904ee053402e86410db6169c31c85a90d96607417786a9059a0ff4a1c8bfb287d2876124972d04ed0ede6b48c0504222cba155c751155509de02e8d4904ee0bbc72c85a90556359c601821116590aae155827705de0edc4a7805d1a92396432586db0c7216a47468345069634b41be8e69170659e46478e43052251b41368a1d14812e0e36d864b068a0df41a586410c9218e4365832f303a0cb4699941926fe0a5406f94ae876f017413b82ef0c961b6c60d967e8557017413b82ef1d7a352472c83b71d465a4c03b807907b20fdc1988eb505c616145c18e43005a3a34155967f070638c409b80cf06c211aa155cc03055631346864b8385de0174b578dcf1d1a2e0c0bf8189031a384c7188d8b1d860204b9843b780ba09dc1778ebd076e5abc6e784b316472c8c68643b780ba09dc1778ebd0c9618e46958145076e0a441c195c72db238c256dcacd06ce2b821dbc05d04ee0bbc40c8e8c84ef1b2c02e83210c82192c36d85a70c7216a42d685ab0d521aac15782cb06fa0b1c0728345040e30046259639090a0edc67c830504ee3a8c6958ebc84ef169c2d48bef13ba09dc56d4c018b5a169c02e86390c821aac16582c7040e1b6c325837d068a0e0c3548c8d19be303c5f78c0104e6355456d8c9b065e4d4c6468cdf0b662f6c2c48e9c980330047424d559aea16246c24cdf99be3af267ccd492752011c67c4d519aaa3a92574cd511c450bbe57485a70b520c641778d669aab3ad42e88e509aa3385c2e88e309a970f9c1f68e9c9a9316a42d6965e95b72b6c6b14d419d3216cc71e4d399c7e12cc6db4bef8b4e16a45f78d029a67192c36d85a70b5a1b2cada834a9a5b24fc509821111f534ae74686db0d960c14ace8dcf09662de2685cbdb1c612c7e3788b1e99fb34241088bd499f316a4021893f142623ec2c382111392394c6eb84c51c9d323671f85891c2901762d485a70c2e09344f2861d08020fd41ec8693191a16b410f86410c961b6c31c97630d5e1cec1c1837d2d1a0d1402e4c95977231e465081c71829017602e881986c20d64539405dad7638747428e831c6e39247408137019e00f4113805d2882206422c84791b3a516464a4c4b839a2a6c6a98c4b163a2fc437f82d704aa1a0c10883652ebd334eb7f80a2998b100464e4c85990a05f40b58db2996f09344f24c9d849617a2607c5a70b52303c550482d8b4e16b44164c9ba8b60d741ab8b56991b169c2d4824d191932566bf8e7f083a3a0a646c3fb0c392c7e32e8b1e990b521c6da4c5b880217a262bc23d0439315603980710bd131267338e4104de361a622c241043d30ee1ff86aa8a1f102c28744d5806a192c31c829503fa037c03d43d38b5216ac26a83d28c0f17443034c339c6616cc7264c2986ba51c2607caab0bee2a92600c5891c3909de60085f7081209dc5524c019556317c13bc35d04ed2fee50985f714552fbe68485f71a1d2f6eb4d8e14974705fcb6c97031b9d2e4e1c185952cfd2e0e0b98e8c96571d444f14b238ea2343a58dc5a90b565cfa574c5a915d217fc575c5f51ad12ba62d385a92efa358a416c243040d0bb624e882c84ef0b54379825503da09dca4682ec954f39042d98e9e953338846c0816b1c0d0ad611a82b494fb160418c4a2181ea5b6a50ed6ad1cb1286e17382e92441285e1fe84909287250c0e649fbaee634324f2c3ff0bd1278e5cb81051a1d27863a98755063127765cb8b8d0bee2e424e9c63f0c8e1aaa4ccc751172d263e3a489778e960c624a7d85f2a3a07324a1c30919f525061fe94570a0d24de184899891bb4c9c8188459263d22a6454894f0ea2255a454c8a912b61d244ab48a992820114021887d2c3e10244a1891511ba08442b281192219227e389849f0935222603080650a0d21f634787112fe112f603080650a0507ee01a970a815319c40fc9722812b21f40fd80950151126e021804709c512664c38985004d08ce2b38569196502a605481979a5e159466a40a98152355c2a98cd48153594464f81971a1a02d405080a883d71b54bb7419799aa594464f8663016a34340cb80a9972a178444b87c5128e02a20cbcd0d2ca2327c50f8a2305b24fdcaa48319165a21246b383711d8a08442d28d612a9e080c1298aa8812b1d2418c4009820a178444d8789032e025404c8193112e207c44c88530dda198c1d18b1f268650f425e823307da07ac24c849b026e002243ec1fb18ba15a460e41fb90fa30742b28c350e26127ca63926b0c8a) (q (ReplayFast.packedGroup 6 0x34ce4c7805c8ed31da40e64d2b827a075a510ca210235345e34a8cfd8e360c623a3c6d10c820e043a34cf98b4e16a423f86168d4f169c2d486a72809337e75c84c51bd5326e24a84ba991b192c36d86390d965af414a83830601313635786168fab1b6436884df1d521f5475c4c29843e3952600c6410b4e18e42d48617193a1aba113c2271d6611647554bfbacee2fec26084c31bc52fee75384c71bcd2fbe09e95709533010c07a813e94430fdcb4948519b6a38a40c58d74909f038ca2647d78b4e16acb9d47d59d8637ac38d84c52bad089e22d845f1d49046e08d8dc32d86089c7038ea103663782113c2271c42046cb838dc28f771b4436c8043008e137a3d0c0412a811e6606d81d68f0310fc2a5476f828653723b4c5a70b52351a312d7d501450f8621f95f087a7036c051801b2bf10c9e3ce84e2857b010442742378b5216ac31242279d42089c0d08e06844f046c6e18033034e06ac6f08da10086288208dc7d7057a089c730811b1cde190431c82371d3e063473f42bd8ede360406d811b1cde040436d85a70b5a1b2ca7981d7043a04f40a58e4d0602378474e8209061e1c7c3d042378b26164474d8e9d0d5e1a6c38f8318844f046c73781310b5216b43eb83272cea393209fc5ad0b5600c411b411b827e046c710413f86fe2144747411b827e046c0be81811b02536474f413f9c0e05cc73f411b82361e640158d491c9a00f41138bef1cc208a415e8e21025e04fc14e8da12b7a0f4c15e8a9887a72fbc7308d491c9a00ac01e811b0f32089c11482bd1c4204bc09f829d297a368209fce9b0d3604fca5942bd97de39846a48e4d06fe3a3c14d86410c963a6c36d86390d5e39fc1a2869b06b22b72113ce9b0b4e16b406880c5019639846d08d812b3e2fec73f8e3b04ce5b5209fc3d907a5046e6a48e4d027e37840938227005600f43c083e10ed2046c3ea8ea0823703ac093811b062a3a3c1be82bd1cc10f862d485ab07b20f4c65b8ea307c20f4474c43d38b4e16a4614413f90a23a3c09f837d1cc104fe4288e8f027e0af60668c00827f3934114813f10a23a3c01e87bb00560af46268768857b169c2d483d907a60af47514c4d825e30061bf8e20827f04fc726803d0056169c2d48c011cc208a414e8da1023a006c05b8073017a035406c8e21025e1da4614d6f52d713006428837d1d1d214632083630da21d1c02e87391d410af642882bc97df0e0c3ebce2102fe39fa113c5a70b5a089c1148e3b1cc2567c3b78d808fab12fc2d485ab0986131c74e98831d311dbe0c48e7e864f30a45f783270ede1f546008ea30c82169c31c85a9126a2ff45fb85d1154a3a6435483f128711e8671d83210db61b2c3d047d59c760c8436d86cb02861e866e1830305d22d0a3b7c24b0ede01dc2f4476f993a1f541938e3b03b25aec070822b0b4e16a403683ff07ea100474d8e991d3a161430b86930f4236043b780c52da636823b7c03d0ede015ca2087a30fad1e8601e95f5191a1e8402b94410faf0f0410a47d584960f642f4432781c208ac190803d0b4e16b401a882d0486567cb668c0f1b020b8c0a18029064e1f5c62687d5191a4eec1ec82c70c41323606580bf1d363684020931c8fab00a4115803d1d4617446008e9900f60f641f887d501963a6a626c5a917f9312e03f80bd016d0f4e1ec8d4b07c20f4c74c4c2986160e047474c0f8db61b2c18096cc97df2fbc64e84010e3e3a72600c5a900ca011c4948c9d1d3217447514bfb80fe59725f7c71d1d452e8e06080cd1b312e4e12089e4954b17dc2fa831881db2a940cd819d1b1d0176076805d17260d9c1b88ae0972703b41b1864b0db60d125c8c1c716f1135618a8dda80bb1354076836300ba0e1a076cb910b4e03b45fc805d0c82192c36d86390d962e0c35586af13ca091c14882ff14ce30a45a24b9181da135636585a917fe169c5fc805d0db616b460285f709aa2e0c16382cb14ce081c1ae82ff16892e0e602875118050bbe1778e1a954b374c0d78d92909f00cc2d685ab010e03bc01342ab8cb219746b0427785ae0954c4340ed84ee0aac427805d0db61b2c5528ddd01da5b0c18040ed81da2aea552c0ed00ba39ac36d85a70b5216b4365830f1c92087c9c1824105fe277474640ed8b5216b407682231c9103b602e8e6b05c6169c2d6830f1bba03b408e8075027608246df40ed85c6017473585a70b5216b42d580ed1b7e5a541048e8d00f217441e88e80909f213c13b8aa496530d7c1ac8b56954b0d7c55d484f84ee23ec42783591a662b82442cdd71be617446f1484f8d96017436d82ff0c9607f442796c50696221250ecdf91ba20c3c6fe488586b22b82427c2c70c072cb43a88b2e876f39b4725830f1bbd0bbeb448e16855716a459482778b5216b4111805d0c961b6c31c827705560bbc7228e49071e0d2c1db829501b6180c0a581d70b221ccc72a460380ba391c36d864b0696213c3658e530e3e28ac5cb967129d50ede02e8e4709ea35dc13881891b725c0c729871f15550bbe1558277042216a4696805d0c961b6c1c7834b2c8e0bbc72e829d1b390bbe02e86db0b521b2c1af836117222a9417f81fd2d890aae13b805d0c961b6c2d482ab1a5a084430183810696221417783b6910b39ac70d817f1af659c46de42ef8b521b6c325834b00ba1b2c18783231722) (ReplayFast.packedGroup 6 0x4fc067814901da014401880bd0c9618e410e83c72d5e042c1488015003609249bf80a4878f1b4406780ed00a204fc10e86d90b2a08545fd84df00621b44320873f00ba16540a4864b0c720e0c1bf829105de09144ca9457131d087605e987c827f014407695f1087e5164067813f0706112c0ecce67018636a209fc05101da0f1caf840ed819e014405e80ed043a04fc0ec811b07421b6432586db0c720264b8880ff30fa0dfc0e7851f868a058a10ec0bd02360e8432486d90c721124b8895c10a3e5bac75880c51b5104fe07680cf00a21b4432086db0b4e16b4365813f2b3e0c0c10e85910e7e017471a84d507020bba26ac74916ed0bbe36886410e7e017408d83a11b821ce46e68eba843b033c05e81d7027e033c05e86410c7201dc03a821d18021aa4167421d829601dc3a382c7180201742c08976827f014405e96d3027d03b606786db0d9603b4b5482ff00a2033c07682ef01de02f400d80a32d52210431c864902360e84052844902861b4432086d90b4e16a42d6959f03fa08740eb85210b2256bc26e86170b020c646ac8d472b563aba177c1430db6169c2d686cb013204346c0813e81db033c02880ed013207661c1813fad9236640628e6281db5abc0678051017a192c00d83831129033e028805303b2014c02880cf01da006c14c8e2905de37d2076c0531bea014404c80ec819f0144029811b0742169c2d485ad019e389426a813f013201140238d9301863864acf8d791a162ba44f644d580a6033c712805101de536426a8e28819f014402980ce89ab36d40c68e1c85df05ec70e41d99c4a033e0628c4b1b25026601885ad0b561e82028c0cf00a2026406480531c3202f4c2980c9017e366405e8dbb02e251b46fd40998b0e02640f88237019e02fc02980bd02360e842d385a91af2076462b83831ba6364c7138e3115d2388c2628d1f17b651b4b578c8483b3161c04c805100a607646bc81f1046e16045fd8bdc83b3315c6bc81f1046e0bbc26a81d9105a16040e682c713c107662d385a90e42379c6f988850c0a0762390c7210f19135662b838109a91c8608d83a10b4e0c3c7278e59186613143908d2283e31b4436c81f109bd1e7e08d85a71a7212cc3c38dcf1b6216cc691478d9cea0c3c72944f38236169c2d4879f1a7213ccad6878d1d791e7e36d86cb0606169c2d48bcd179e2cdc6a0968689e7046c25987871b622f7204cc0cf0192032c02984f31c4a398c1c1879f07e6033c06584f30192398c62b8e511bca19042d386391ce60c3c64e8eb501321aa438e8aa517ed1e7e06780cb09e6014c71280c91cc60e0c66280cf0192032c7318c571aa2026606780cb0192398c62b8e511bca046c1d086490c7211342d48e73061e02645d9478d8b662fca279c051017a5134279460582360e842d98c332d020c3c6ea44f387fa033c06480bf00a602f408d83a10b4e16a46c98e19008236e46bc8c571c2e2ba4279943b006a342c4f544f39c62374c2d48e1b061e1c745fe4051819e0324065805302360e8432486390b52014427986050b2a08dc2c78dd31c32388c7148e2d1af2315c263842115d2114463e46058192032c02986d10c8238947318eb30e7e017439c83811d2113ce27986d10db236e427144f389f21b4432086391cc632741d3c73f0d5234ca028c6d10db2137406780c900a6046c1d38587078e13cc0288dd30b262fec3028dea89e7046c2d48e271cca164c6bc8c5717f63ae4ad6842118f90f1e3688641057b11fc02ac73f1a6501462b580c9017e014c02880550236169c2d482bd1c32388c6bc8c570726131457483c718fa347c3fb83a3106213ca15ec11b0da2190432486d90b262fec39f851900ba181475f8da902361e343cf84b3057a372a3cfc11b03661e342578e0c8b0f033c05f80cb1bca36942c38eb28c0b10842578c6a8b0f02f40d9946d1c110e9e2d485ab07ad08562ca823703e30fc42c340cf9ae2362406781f1037a35b20f8c0532c8e35d2067c1b31ae5014e0638053018235b4a3e96b480a7014c62580ce80a716b45d185a92cea030462580531b4e36e46d1811b174635e46d785ad0b4e567c6ca85b30b52365c2e88d5b1af21c6c6d741d98e42356a029c0c1189636e46d1811b174635e46d785ad0b4e567c6ca85b3006202f42d483fd00a6363c62b8d970ba227b4a1d8d9b061e2fca029c3fd023603046258db91b460e4c5d18d791b5e16b42d3959f1b2a16cc0188055017a1b442d48043028250ec03d8d9b047a365c2e88cc900a61fcc1d38419091a4a043fe8dad00ba158c1e3405383b2015402987a30f3e211410a81f1064618126a0c11b074235042e88c329b7316a42d5879c9af30ffc35343c387260f0a5d1cba32b7a35e26dbc5a70b5a3714acf946e9b67093499c4da19c1a05a46e54d9d9d7206046e34d8b8b4e16a42ff85f913d935fe6bf816f02da3a226c0d59f05fd35fe70681871c0135e606680c71af135f626293b89af700fc01e8e4e9aef337c7544d6b8ea233da6b2c1351ce9033e06796d699e733d42fb8cf29ac30c245b84d5f9d7a5b7475644d59c8e13547364d599a262f7461b81571439355eaeb96ab0bf217dc6904d558b4e16b46a5d4f304111f5e34b87d6944309349d447d78e3a0c6208dc11b14421b4432086390e7e01743eb8d498d52263a6a3c6952cfd))) (q (ReplayFast.packedGroup 6 0x12b4035806d087250cc1bc86c8817b02f40f689850ea2262a05ec1ed017a21be47787f38ea223d205ec06700da07b420c848d001602dc1b48033006a02f40598fd31efe0bac80140bd816602f40f6846d0cc60da437786890016019c05b80370fe6253416a835304ae4d34c4387e30836367cac240bd86c602cc033806d03da106424684ad001602dc0188011006e50cc1e880bd083a3b7422b8ed68fe712b40058067016e0de40188037201a107476a470d8ca21132256c0d303da287c3a88a26891f1c34bb0436983da241c3a8890c83db00c401a887b00d20034007806b0fe62434465835d06d2086c198893505a6123c4fb81ed023a523a247c8f5006600d401b8669091e17244d78a0b0be61c34108886f248e12b484147f3806200d443d80d300d200cc00687f31222235445983690cca23f4b0f811f12060d841b88119207e3bf4895817103160de4a0a88fe8fe701ac0348873066201b4b0f850306be1fcc19188c68fe700cc48e891f0fe66132463c00d00d2047c0199091223a041448e8119132521ce018803510f621ca460c36b310d21ce06988d101a60d7447c806900ce003c01a806b00da086c49d83310646484c91b81ed042250fc2478a10908b24dc4ef483182fa05a478442a584ae0a92364c94d0d9224b40e389a88f3f1b843cf41db83b64a84175909a817b02f480e902308ae406a370c5ff0bee281210ec2eb05d23d020edc2e50439034e3a581db01a50da637186ef1219076e0ed8368891f19a442243698e9224d20edc98f091e1d24376803706d2254c37081db12e614ec331827710610da6247874911ea00c401a803710e622d4370890d1196076c4b9853b2a4a226442f88c106d227da460c035006e19a42e488450be6526450548b5806600d4442c0a126b5211601a80372c49123e3a489d10a56125c3a4870911ea0dcc247898a90631d243fec031006a0c6443d88ca8fe7041447e436987461fca13bc36906ae09da3f9d52528ca4d2a3eac99f124a071c4a547a38e3e1c7499747a18076528a3cfc5f913d51b863a486e08b9b19a42e6478d84e248423b4d06d1e5205c48b347478cc652fa390c1b7035e43ca365cfc903663e22356d15f2b0e43a219bc3370a19161e33485868d433ba4832816b209d19be38995b0867b12741b387030dc60cf439997548ccf0f049e44605927626cc51381c712b117961e884e2887300d401b866f0871161e3a88a1e8873187c2e440d38e9226ba045c5610ad225f2044c03d007257848868f9f01121814782866701a619ac33791cf0bca43f48aa8587223209bc46388c1011616cc8a384392281161e06b982681a70224af085870cd2034c3509147007a443433380890b0e19a48e790fd0c0a3c1420e88b512ca09bc2d991190d464552350c03d221a199c04485870cd2473c87e86051e0a57841f886a50d42563488c9155228209bc2d988c08b0f00e47cf95e10b0e451c06c93ac8b0f161c8aa808b0d59161e2c386670c0a3c1404480391f3e00f488682410b7616f48a090fd083a22d4137911901ae0b3a356c6670c0a3c14463809b12d9161e33386051e0a00f488695e1239e179487e9155011627c44b685b30b0e56348a046678c0a3c14044803d221a5784339866d0ce217948aa866707e2161c8a3808b12d9199e04486710cda19cc01c8f9f2bc256348a08667228e1a9e06c848c8ccf578401e910d011219b433885e522aa19cc3028f05011610744b64605807256f47cf45e584820fd42f1861a8b0f0fc41f79147083a4502069d14107de5632044c0391f3e022406c914701a63c1406b911900e200f488695e10436088493481e30bca178c87e829322aa1ab4137808b118d022601c8f9f007a4434af08df10111022e2c386992231022605b801f003a022404593a72fda0f422c3c0391f3e00f488695e11be237bc2c38693007a443401c8f9f047a035c16795e10ce61a549d691468b0f5b942f2880e89e70a7415c4441ab320284b7e43eb8506534a10ec2e9215104fe32f9618819f152c3338544817b02f49878459261502f622f845b2611014602980bd1ba60144067813f043a363cb88945907d637640688de5087e112c6f543eb8b4e16a41638616843b02f406280c31bca35e46ec413f819e02f4028813f1bca03140688d8f1bb251646f982c7042b27843b4413f819e01443c080bd1bd6033c029844b1ba5033e02980bd1ba6033c6f9813f042a164c2ca81f117f637ac29f8cdc827f02f402880531ba6033c6f9811b0742190432486391bca03146c79711089216446f386a91a2d03b628c96ea819f014c05e8dd300a2033c6f280c52b7a363a067c6490db2164c67c85192dd637aa05ec0510c921b6406780ed027e02f410a85930b2a14645fd821d07fe1a9c67c97112dd6076210ec11b0db21b4426f85a70b02338c691853f07461f5423f8c80817b0144076821d2be210fca2c83eb03b202f4051864108820f1a1f5c05101da0874af8843f017a028c00d84f1027e033c2d385ad2b3e35e462b944d03e257e411b84f30e42287473c81751b79087606780bd289a087409f80ed019e014436d85a70b5a1b2c0f8823708963ae47548cdf07d6567c6bc82ff1d865aa43cf8cdc87d7033c09f80bd0c72192c14886db0d96614c1808d54878f14e429983ea843b03b43c08050827f) (q (ReplayFast.packedGroup 6 0x9f6014802d04fa1b9e12988f2884f125cbf24279a8ca16e213ac27513ae1d4c504427584ea280c3a88a0884eb26044d482750e661e943d38967084e1b9c13c8a0f0e92282213cc8eb005200b434697d32b5e09e446147a7805200bcbd84279855e094c13c47a584ea1ccc4c088010ffe207c99f89a50056587c4de8a092c26268a373c9a90f4e1fd42dc89e904ea1b9c3238905134d1b9e4d489810f56201421382752ec6269a13ac9a913021b9c5048749141e1a3449389b308fe56bc13a976311d60abc3d288c30d1202cc1b887af28ed09d6014802d08fe56bcbb182af04ea230a4d9c54112cd109e014802f08d211fc2138966935326a450449af858e30c24d4c66312ce11fc33288c30e925f4c50746e7805e26a444b881f14121d24507961f137a1b9c4d149a5934a283a4d4c7350dda268a2dcc02d005e1bac2dc49a786c2230a482c2c72c160d7c48249a5aa72249a13ec36104f92506110822300f200941e8400b8016250202cc00b00b109ee005827a8d67002c359499f801634924c9c00b16a1262e00597ce930b002c9fb431180160c424bbc00b2e8d25ce005977e92db002c9bf496b80164fea4b2c00b134d2566005945692a7002c5ac494d801649c24a5c00b1cbd24ee005943a926f002c98e4935801659ca496c00b2a9524960059572923f002ca5b491d8016506248bc00b29710b1600582c49227002ca284911801650d2486c00b28711ee600587b8920f002c9fc490380164fd2457c00b115d23fe005939491fb002c9c740278016009a03dc00b00f523e60968d7c91eb09c41368ecc91df09c41368f3291d30a5412f825d02bd238e9d7837306da2e9a20bc08f082d0ca6375832891b71c94c0348d78db21b4c36b86cd30dd235600583fd2859201e1b3880691a31bc45514437858e10da0c8c68b03210bb634082ec91970dc4aa842778cca09da463c3091ad5119e2ab8466880b0d4c202462786d6189a0f5c6dd03d50a9e1b582a688d700b423545b78cbe3a4a292c6ed0b6d045e292811691831bb468348398dda2c821b4c70f107102360468368917f1b5c03548b588d2351a1cac64507291b9e37395308c530d9431443c387b60f0a459c2d9006519e633c8a6c91630284a754837814220da182c0a106090c0605083008df3028437c408980760222439c0a12b9521be378974c90bb0dacbe644938cd6124a41cc49d107121263769778908b0094bbb47fd81425d5a3f9c0a110911f561bb8b088f3f1bd4ac146f78dee5ed2370c02f10b91b26b53811a8c3714fca1e46058016100412594508b930a1ca6f4587972e278c555984b1ac515fe1ac94ec8673054c19c4535833a3e72279c29d206512b611494c509e5123e8a18459228d1106023804123fe3f2422c91f88873160c2bf91fe86d3002c1308d148607028418142ff8c22520a168c00b2e2d003e2a0800e8403042c011807100f20804a7897d6852701cc038861e83db174ca35846082cf1b8c3768cee81a71b8c377942680db42bc7bd81bd208101ae0a3844080d30a7c14e925480cf3fb47f1829b202900d600f81668067028417f40318ce6097c04f82928023002c0219462801f14cc644400d88c651a4bca400b8016003416880a13039003600786eb0cba00cc006801111ae095c03388c080230034019800f0dd6605c008800d0066003c375865d006200d4033873511221d449b0947b116221ec477406786b200ca01bc6370c8e0a5a008c00d00660044190800f0dd619740698a2711ea24d412b8365310e0d5c46587fd2f765c7c1be943314150036399800d108a1d4c29a89ae801b148c00689350ea224b49458541122d003601980110642034c0068a2711ea531c1b2862914150036019800d01a6071c4718037298e181201bc033038e1c0c0088321001e0d949ef89a480670044190800f001a034c4ac88db1226254c38194c708120dc49ef4011801600cc01a82fc801f00340078953001a003c01b800b129600d4af386690ea22532007c00b01a601a403380330062003c01a803700d601b400881ed29ca50fcbdd821b124a0bf443d82af06ca0c84b9989ef2f8e19f424789ea83db00440058035006e07b4af388bf06ae2494a3d82d706ca1f8c3f0885f0f9e27dc49280d300d601a4033806d287e61aca6389ea83db07b400580a1006a00dc035806d06d21a4c3a889f70b96531c30f4369801a0da43ea89f686d3003433486c883db034c4fe8587144d00460058035006e23a4af3866910dd003645a800b895a003400881ed08720da400587f2887300d401b85cb2e4e1722005c1ed001600320f6c4ad002250cc0f6806b00da187a005c00b0ea202cc4c54369895a0044a19800d03da1e7c50585f513ed002e0058067016e0da401980351fae3e14175900a802312b41bc800d00221d444a94011801a10e40088363095a0da405e8751298e282a21cc7f3001902f61a9934d054a1f8c34b8c0c802300343a88934801b07b4006843913de12b42f980110dc20c62008c00f00d6086cbe3400d83da10e44f7865d017a25ac007800b001a004424c88ef095a0da4034806b00da21cca63821f07a2186c502831911662704b2889cd125a0cc42af821106464902459c3690dde00cc01880352c6e0f0442d8f63217a48a444982eb292521ce0f689e113b510e605e81ed12d6) (ReplayFast.packedGroup 6 0x3fac0de9114852f18e432582969ad718e432582949abb42840b4919a9ab718f4a834d598c6e60da648cd5b19223564770818f20dd356e6ad818302fe061c7794d5baf5a06040c28ee89ab30634abd8f2a99233c84abd90648bff47b483981891e5d17e62ff85f9192135561f983d487670fe41d9433b82e23c9a12ac255067535462d185a51ab9351e907926505d2422a5d1d18317463faa6a0d11d252a0c5491b40e9851a03a2400c8011efd2e1e34997c50bfe2e1a691cd411a464284174921e9a4b34948354d419a460b9c172907a9a73076c9124d25a3ba0ba48e34d23a42e425417592989a3f00fc01e80391fbd20ee200883a9a2f00ac01780291dd9345668a819b0342455268ad0df034e470a685cd0b254644d418792509a17342c890830b220d342e1868315247527ae1868315247d1ab64f586ac96a32d447e14d07805600bc8584c598c7e3162664c03b199133e60d58f86935b117c95846ad8d5a26b47d181bb2199337e0cd81a5034e46aa66ec26d0f4d332601e80391f15326e022823d00f5322664390f705d64472643c2e705d243e2642c0391f39312e24e95b89867474c8c1819b2229303660691810376433a606c1b5035e444a493c577124d284611c8a10931301044c44bdb9dde1a5477b49eb935a27ac0d481a51f0d2f3e0fe832d05f92ece34a911a974706bc88a4b5b8486092417e4b599fd61a547f840c19e7e1a5479d40bf81823ee405f8f1c94db1c845364b51a1da06f48ff4b218346069c7f74b09a3a61a548eb4ad9a11e1a5484640c79f72438c0de91d48183031c0608ece95471c3cbaa4aa18ea21d540e64a9f8d26263c3a88a2a953b0b6c16e894d12e60e7a192c30f06492a168359055033a3dfa535c235026229aa536cf712092068c81b4a6baa9a0ae2530c61f10fa01ea1f7c04707de01ea51dc1a321ad289e06180c91d9523e601d88f8944b06ac0d19154943f06ac0d19046943b068c7824a1187da5b3a507c55b1471283634d8f6894171a4c4a74a098d364312502c3830066567c143801d2e4912ee19684ba92f3153c4bc4a039e5205dc8b349fd9e5a45ac0bb91ea814f0a1c05349f785ce0bac90a49f585c207aa4f8c9c116b521fe350818310fd27be7de915d035e439a4f6c17302ee3b82350d47f0d4127ae86a915f03463eb24d6c9ad036a067c0d88f88935b1ab40ce819b1f251c863658721033606847cf49a9935226b2365c9eb0e421b2a4f5cfa3219a06f48b548c391863f9c76782731f99200685b90b11002421a319c2110aca0f0431949e98c2e0fd492e965293bf1274a65976c8deb1bd4abb490392064f8a4edc14901c60b424ebc49d0ab614324e8c5a70ce2194a4e7c6510c8e321a319c0b30d12503440d87d10c6661624e6d66d09f624da4e2d6032c69270605a832306311c860ce8720937b01d46e442658042006c1324833a08641ac0d18f7e8b1b20cc2c649b3a3de42b40b491a8935f044ca4e819b03463eca4d6d16b0b1646d24d4c5750aee45924d3d19520b60ba48b849a582de05a486449a3804204324c4c0d700f526060d890f292e325c47b68ef502ea3c5a4b8c971237e062c82d497182e205e48644967808a090403d4951a8f628ea477c55303a2566a464c8ef119124ce0c4818320e11e6e37886f517191e36b25878d04da09cc79e478d8f1a3cd235ec6bd2b8a3c8a35ec79b02fe1af2493c58b0b124c92485cf55214e05f48f54905a5b6429c25992ec8b6709cc2d987a691eb01cc03c82ce91e706fc86948eb91d61a6c34b91b691d7460c34a91889193487c1378f4e918723d47e7826f1da5219634b928890af0dd41bb8aac909b2134973857723c921362ba858b23d520d61b8836b06ee2ea2412cae106ea2af2410c5552cf5201600f802504c920061ed84ac8fff43740d18fb48ff747c489d819b23551fd61bb8aae8f5f487494a82e921391e6e3cd909c8f5b0b6c10347a78f4e2a843a48a9e8f5702ec05c801d00e2086a3d3ca61153e1e9c53581c715090ee605983b88f4f0de49418a9d0ea22a7a375c207065a5f42373d0a705d2488a35ed06703063baa33fd05f03063b8a32fc1891e3d18ae2a9982a8beb091c12683028baf1d4c69845d3afe228322dcc609306516661248245051d13de01982db043511e634d80d108f110d631e8645086a5bcc3ec44bb870e11de1218032885719fca544427921a1aba13ec6690d5d09e6206839e84eb4cf4979404f8102057a026d5ed0b31012e32e82790651012616995268003000413a89f5009627140268a25131e01244e789890aba26b43768427281e5222024c04d144a19fc2d2965112e2198c4c4840700921ffc40188651132178448586e72c4e2322026c5a52c3e58bc4c4893311e60c641b18379042219644a882fb04ae273caa7965112e1012e13a8989135a012c410885f0bae23cc108893280971bb4017802b0f5501263318048800309d413e865f0dd616e442a882300021eb44d640018cbe16e442a8823100a213441286eb0ad600a401789ad0a7610ac21287a70c560002024c5410f4d0006024804b009e0134017802b15b212ec27b86bd106a1fec00084770bea174a3d6c02f005614ec64d47ab8a7e326a213c52b084d1e961ac833884fb25c413a865d0b72215c3d6884d104a09f446488f3126652642f989af1549)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cb26d1cddd1b4636bc837816d20b136be6e2817b2091368e6ee8da302fe36ba6eecddd20ca37148524ddd9b4647a40b4919e934b37744d2916b02ea41c24d2c9a50302416a6eed1bf219205a49034ddb9eda46fc0b5920685b749a411182db0065373619f837a9b93090c1064da5a9be32426cbd0a5212e0b9483e4935926a38c2106c7ad041936267c08edb02e23eca68ac1751bb5326600e81e31129324e9ae94d306912c865908dc90342069c86d4b21a2d243c40d9920694db3c1c77d81b31e5926be122972c81073264649406981065c340a394c70d2629b429a95d100d25c0c9ce89ae80d3020c0a3850307f257446cc84fd14da16440348ba307022c82034ca6d0d264e74041970709fa16440a395d1298e14d4b868ddd07025084b75806896435e1c3a2406996421a540344b21a0664c140da91c094db020c0a395d10d26531c6cb8a6d2b8e5b0c5904a6d94da020c0a3850307f213f4ae88693298e365c22997030b225b0c43f4ba3ad3a57e2536c083028e574434994c71b2e29b4b81970d10fd29b604181470d26531c6cb95d1116a13f42c88db12e0e1c9403586d30a365baa50bc0ef2b1d20eeb2986168d4f0ff435347799b6203040bc88ea8863345498c40cd81c6165450b4083a9fe0334a638693010610c43bc843f2b7a365c4d78de902c6150c27e4779819a10c46c480dd2b82020ca638693273a20ec4d7853588024e92218cba3019a3624041939d14da10c43bc853494db020c5364ba3819a362404180dd298e1a4c9ce8ba30b3a577cae089ae9b13020c06695bd298e1a4c6e64a6d8b3a13f23bccde90ef120ee21f8dbe8a6b14d453681810d951de604081630ef2057a041c08307021d1432286372e1203340a584ff0b2220ecb8a844890770e049ed87430da61d1432285910a32058cade80db2d6618146d28d8900d301a48d940838106033427f8591107602046f4816302be103c3bc483b8d26531c6cb970916420332041d4c7019a036c34980a52b2a020c6f8883b2c12185a6f8c0cd01b65704b848b21ab7a2c820edc1db020a41fa5acc69b25262d640de911a9b131a546c490cb02e647025edca091b6205d447540cda9fe366405c80cd09fa163c2c8869317b537a61bc93da819b033427e8ddd1bd235c26eec14b2e1237726f4d47d0b3937460de8dd0819b53fc0664dcd9b2e37a2066cdf1019a1a4c5d1939d17b7531c6cb8a250d2a20ca066cdf1029603841e28df107021d1432294c727021d0c36993db07061a4c5d185191b2e058c5ed86951a1637342a080cc9be3531c3498d991b2e02e46f484fd0d26531c6cb97090b2237be0608a09031636c26f4c0c70d2e28965128fca97470ff45da4b2191d6364c5d18dd0819b1d445db40c79642031a05fc0cd017d378e6f1979d2f4d378e6f1818302fe287c7634de3adc64e144854dbf8b1e1222590cb212f2644626b8d4a11b7e5e840d38d709b7f36fc0d581a703023dba6dfd79b031640e26c9c6950d364a4c88d81bd1fe1345622f9028935f1b2c4d786951a29351e6c9816b02d23b9a5a8c33b0d3620c219dc33b20aa36fc8b2433b867636fc0b58eee86770cec835483390662d440be8de288d70ff42294129825211aa513ca271a8d379e339939702c5378e78081a31db12c266f18b0895b32b6488a4de3818205f450444a98d2a1a6c93d439d873a12a2062c0cb01a203147674de185be009a319c3710c65377e5de80b315893776b8a84529b4706346e2817522b920c641894848a171bb42854a279b4642241729074819b03345134ddb831606347864dd982e205d40b98f5294773edc51d91ac97b7370c5ed8dd7a0ba062478c4bdb82e605dc5ed4dd58ce60a5251dc2a122f526be4d78dd5033a28ea6eacfaf03363e626e9c06921ae3ebc0dd91a480d3374c0348f989ba706d40d7913497472e8c34b81af2291373e24e885c84e7455c139915c9ae75acc1629788986735f46b991e890ff2c24475819b10fe2ece34d8bb290ff2c24619869710fd28360b6816921510306060869714192b6634b91488a0b0194030850494132b6434b8a089b6336c434d8dce90ff21fc4754dd19fd61a5c8164dcf8d2a4a426d8d2870d2e4ca24d7d0ed1f8606bc8b2487f8336452229ac87f135e14d4a4e406983624042033c06900ce36c493e48b5acfe22d434b8e629b9b43047b2817123652c269008b089b9346fc0cd91509b8b06040c3816f209d366e87881bb1f8d1dde6cd87771dca060c8454d9ba3a23c740c49060944b28946cd8fa09b2b5bbc9f9441188a60fe4208477782fa05fc79c470d8c7e1c32208c453003e10443bb4d89a5ea468c0db900a9afb35f46c48f5302d6467a6c7c17b031e3c1a6bec16d030e35f22ffcd8f0bfd20c66ca883102d63b926e1d1a3215205c47ab4dc1a4f247440d391109b7f05a40be8f109b7b18e432484489b7718e432484508f5b0c043d682fc9b630a849184daf82e645a26d3c94d06013696ae094212dd5368e6a382eb05ce48326cfc3f926e1366e0d3903493db01e44f64d9980e601bc2814d978802187c4f6c0750a0521fe4d790da8d4321fc35089ed301a41226cac8312095364e785817d2099363ebc88f5702fa42a26c4c18502de3c326c0c6712ca535f60c18f149ae73cac0bb91689ae33c0c0be904480d301a40334d6da512) (ReplayFast.packedGroup 6 0xd841af8a548ac71304263912e88eb11d4981455da1323d1c0c592c08ab3158c2ae85591965158e65e85631a213d66ae08e231b32167a784d15902da060c7844f4d9e825b848ec4f358b4a1a0cb4547078e0e3cd22c6c3c10b19292e1af83611495113e23f866b089d3cfeb2c8f4a9e6b1c2479a4473819611ca79ec74919dd29de3a48a769e771d246334f358dfa2f72616c6ed0dc630b2799c74917c93cc63a48cbe9e5f335c65681c717893cb63a48bc29e571d246404f298e9232d2793c74915ed2c7e58f8ccc885b0d642a0842c9e4b4b8496e84c322593c7e3a88d308cb7196c5554f1d93321964a094f1999aa1d4466b4f019a861d446a24d4786be0d645a3462f86be0d645a645fd893a1c042ab83c10bfa277c41f885f0e3658da288c6ef06be1cd43f688910c5e1442378c40b27a65db209fc6f1027d07b61e081ec989f1c6c38e92a48867033c28d40a39a8e3c02042c0ab01463a0422384330cd60214224442d885a313a788cf1102da05cc8394f11a0ba05fc8b64a0da34628348f64da19b4238a2786d6b71c393c1e1ac86590dda1cd2373c6e7253d3c068318f1f02e2456a777c105141124ce7b390c302fa47fa485c90b12663cb40bf8ef49ddb098416f81e69dd70b5c9984ee5853e0a849194ee3a5ea1c7494f4ee18c7a19143544edb9e8242440b8918a976728245d980c09daf1c9c31e8645081e5e324c0d15d0366439a3fdc9810ff53b3e74f915f037e4332766cfbd036e4572763c2c71a3100a601580291dd1308e36d882d06090876774821d1e6113b661684ed1845392e7259015227206bc8d44e4b9c963ecc0d88f9c806b22c401a8da69d6f3adc7639137035e404a763c1b1036a3e6a493c9271d8d3ace7598eab03623e7a750d1b525ce05cc8614927924e3a82763c927240a15d48fd4ec5848e08323e0c74d0ea62aaa15dc7c10575185630a861300f53aee97191b102e642fa74ece9d23753ade7d891a70376436275ac6a50d3e203a053c589014d3ace0da8eaa9d3b431c0b992ec93033a744c04eaba02e46ac0d7913a9d4704b4099813920791df693c9009053a493a0cfcea3033e1df2751d1ab03523ed274ece9d19be43740d690d49d4316142b891fe9d3f06cc0dc90e8814f15c48b5401d814e0a1c00e96609d3b067c0cd913a9d3706740cd8f909d33287c7c14df19be24bc2749c25d30e128767968a1d1db925ae80b913b034647c2316c96b0601040e081862c998f15dc6fe4821904234742b28cc69d1f060c7814a4f86be0d845274a6986c20d645344d9b90b20e3a0d2c1a51b366042746c35906be2d3a741c74916393726790817922b912c6258835d28b912c65a78357149d040e08184af0962427a140c2811b913a0606f95f129a6574a4c0c98122d539fe03b806f092137c66f8817f2191322e64583189ceb0d7c5984e2381be570263dc07318f53886533836714e52c0e7118e2095f74a6c925830f225d284609c8a1089df2bec27784e716192bee58184ed15f539ce10787f09cdf0fdc1f8839e9cdb0d845224e6b8b123ae2731c26f238915de73185769ccb1d240e64483890611f403d45779cca15c42bb920284b7096c0134e6981de4a12731c56d1cc539969968589240d398e2bd85832409322e6458d0c953b028424f8a9c9cc31d240e38d0c9cbf120c0734e539ca641c4796817122d537462bb8dd09c470dbc7114e5d9cba0a6c14f8fa49cbb3eb414e91769ca7394482d816b1de939460be81691e2d393e3a9874d1a1d360e08d84210836360a600c6410c7230043544e4da2a25fdc8df4e4b836a06ec86d4e49a1a23ea40d1915a834b39240d281a32029392689c81a91f39390e20083fd0d6111ae1fc846a9c7b046c1f383db1d5938ae3358e2a9c7740c40ce91be9c7319742924e37987a2c4ca3d8be29c6718f432286ae9c5f0b4c2854e2d885e1aba715d5fd0d5d205629f94ad06521e9a3cfc01d30d91e2e169879e8f0b0b540c987850f164d8444e88149c470ddc56e4e2198ba0dac5964e1f803e5b1cbc34e138bd617926e8c57523f933e6bd08e1322a2068c8184825836e3efa1b9c36706e62092637d1831e7605c48464c0d981a388a54eca9d2a911ffe0e6830918dd1b2e39086cb0ffe069c67c4d6db0ce15125d9c17111d52d6656c8865176635b434a8b5897671a6c6e84ad997662b626fbce211c5e37dc0dc8e1e9c4b0acc53940bd86ca02f2468c52b11a12e8ebcf97a685b753d416d472182a21c8221cc56d08710a9e2af82a6917f036c5d144358c9a10d2206c40d305d012e36988be8013012c004486f8a7a21ba256c03d0959206e1b8881a800700b400141958e2a0652188c66b062107b634081ec9c473fa47c681b11f4d388671081a1035a3812710ce95033e384270ccec11c5606847074e1786ee0dbc4124e13834e06ac7ce4e09834206ac7d94cb9997225e62aa89789c0f091c0f3439987325c6c2714e018d8e60626fec1cd0e92250a6fdc30d0616442a432d29310ca4caa6fcc53f0a6632926f8d1eb240e0634838441f883e4c9c7b6841d2629377647185f98bf2317c1b28c048bf3238c59740838bf2020a689d7711a2615742ac8cb49a2732fc2b18d129bb74bf4983927e9b8b56f46d7441f883e3d8420d8f66883f107c210930e9b5f376c6d7816f030a3c5a6d7d16b02f2)) (q (ReplayFast.packedGroup 6 0x377474b86951d21047e04c86410b3e1b4439f805d191a03fc611882d07020e0c1778e3509a903fe32086d10e7e017431c86af131d026604c86d90b3e04f432086d10e7e017431c80ff2e4a006c08f84d916363522113ce8b0e7239f207fc6410da21cfc02e9763131d02662cf864b0db60264c2785430a3e0dfc1c088b48133167c36c86d109ba02641e9814302360e8432085a70b5216acbb1861701fe0b141eb840281ff192c31c96b11169026636c86d109ba190439f805d0db616a42d580ff01320f5c5fd82271e51220e2d385a9110522d632085a70c7216a43578617116a29f2718c06100be075a47cc4af11f138762c8944c9c37399c72a829d1b51371e6e3811a845b386c11c822d1c8d386e73d822b1cb135eec38882c99bb192c31c829102360e842d38e891cce3b0c7208aa719b935d662b8d7a845308ac1148e5a8b070a5c08d85a71ae915ee2c18e270af638a22c1c5831cd537d62c48e849b8f12bc25a8dc6932b046c2d38961132a0e8c4dd4d659bea35947134e15848e00ca6bace151c3a35d42d98e309beb04e409b8e1a9b5b56f43654227844e15a46d64d9d9b3a389a6dacf0d2d6e37d40b98db4a0f7192436c85212dd638346c381711b9533ce0e6830919e541de00a90769d973dcc0c48ecaa0f317444df4145828a0cb4b80810a8fdf41e454c96c30fdd41e6b618850a0eb190431c90750d5517a603280630bd10ede05a85a90b5a088c7f683b6a0ef01840855075996e1aba805caab013632824ffc68d20bd177e2ef86168d3b1a744ff427d8d1a09f27f6d4fd016938b63358e2d0ca50b3616686470c7e243430a86a907ee60ca734c74d1fd9193e323864f0c7e39a27e9caa10169078e31f81e31fa5395e3a98c5e8fdf395c80540abab2a02acbc487ee9e133c24bc1507381c20b3a837cd59051e356c3ef8208a0db19a4bb44fbb80ee0f42724ce4920da3eec0d790e4a0db06740cd8f8e9adf35bc6ba8e1d031236d2428d68310a1291e1af8361148d41ae38e91a2859319b4346978d01be0b2267ec69719f941a6833871f2541419e38e871b2535418e86981a31f550db6594836d1eb5418638d871f255515be05d856f0171417e35895eb0d5d3ba67fe912b035e46623fac43f2cf905e668a8ee902f2413a1b6c36d06be1fd282ed6f92899414e123983304153e9611a822f24253c4e077804e9d6f3adc2c28dd294070384c29416d9f4a280c0c1816d1e2541361c086a0a07b1c7c8c54c0d981a1a6c6e9502d838e2dd2810c69729ed407e9cc83d0a03b12a4801501b82aa054c61e501381b661f2806c1550c5d402e1e38da09fff077c10d4f0ba9ee350405a4edb9e163b6a7ebc533233d3d9e25492e90d2e49ca7a7cf4f1ecd3e164c78c9e9e371d246a9467f8cfe062478d4e83a15e05f48f84aeb931e0c645758d62902f3f5c74181cc843f077c10f42bb8d360aec40b46ff8e061bfa4fbc9f71f091e1e3c389e29f031ac435783f50d160f42619cc331f0205ec0c6904c9f9f42748cc8175259d3bc612e94d29a833f3c6a0912b061e49123b4cef10ed138967128ae093470884111807513453fc64c78c8a95371f047328a9a9fdb30143a98bf09fa73f4c10d4feb8c7e51d27ebc7530e9a2cba7eac47f0a913f4e17f82229f9b03747e64f0b9e1605dc0c4904c9e173b9c0b98f0a9baf375c0b981771ded3f3e6a0830d0616440a77dcefb030605b477c4efb9df605dc8664fcd87d65e326fdc111021e01bcba049eb93d637ec8924f4da19206247b6492d89ba363c36e892c9dbf063c0bd8ede8cbf3d34bc5865e8e0b1bf438487049f97127c26d84dd0e2a22025ffd03d21020c5484949f793ee05fcbcb465f8cbe476237fc6ff17fd3d3e14d8f4e9f8704e409890a29f13030c06890029daf04c476b4f5383be077279bcf37210605f48e54f3989b6137438a83d09daf04ac81f4dc98c923b5a6c7c6c70d9a13726becf531e72467a619d29d212e05cc8c944f389e6498a382c70517f92ac622d8ab0933730cc6be8d8f1b91265e0e68309132e266c7c44fb9a2be05d483344d189a61342218cfb9086106067e18187030240fa7e1d58b22612cee59d8b7e9f73115c22d90249e2311646fc4ef19e223bc40b590569e2305f40b48f129abb3c446ae4fa9805600b483b4e6d86be39b27d2d1e71f4a4672797c3e91f7130867d490e694933cbc6104a45948a292452981c714853ee61f292d49ea346747a8817121450f8e1f483e325ad00f601e80391fb535766ae91e49f631d245c2465f8cbe418a7d4d03f02fa3bf27d2c16b1ea1398e7908e6323a127de826816d20c50b964fb907905ca424a7a7c29f1fb532668cd90a102e23d3a10ec21d04de45ba0efc1df19313e8612382049e233c440b6817f20a93c468b2817320d528367888a0c95932b7458081c7159135866b081cc9f17493496782a1200d3e261f493b89f0b462c848816923b112b606184ac9f034a748c5817521213df62f99637171d3da697684c522653d9eb2d8fe6888f468485381711ea90fae06e83eb088d3ce60b890a496e7050ca5d4b4da1163ce40b8917e8ccf1c2c3334b3f96e610240e38b3e96772dbc5a681c716753d96b51810f094e4d622ebc74d0bad3d863a68f609ec70d845294e6d86b239b27b0c753172d3d7e0c492ec9eb70d7c1ac8aae9e8f) (q (ReplayFast.packedGroup 6 0xbbc76180ed0e365d420ecc2ef007e5654076c6411d8d017604c8053007e315402e98531b95017604c805d1b0e0624744405d8b52169c30b86930236026475c83e5007e00bcaca9711117e099c1638da903b2372c733803902664f3c11a90751cf1014e029809902360e843688641057a36f2029c0ed0132046c1d086490c7216a42d5805d1d86047c0298dbd08fe407c1db411f807e1b4432086390b2a0e9a029c09900a6361c08f813b813204ec01f411f81323ae408d86d10c921b646e582ef09660f1420e8eb12502146475f87e907a5017604c811b074207c408f8dbd00b907c62d485a70c2e00fc2ca84011801017604c811b00a6361c08f8eb1083a02640298d87007e017409dd7071c1a05dc744405d8132361c75c811b1b9641ec25981330312017208fc5a90b4e185c01f80990da2192436c89db2502146475f87e903e2344a02ec5a90b4e185c2b585ab18e631c463b86e50cba1cd444c885f023e0eecb9b884b2c3e017208fc0991d7200fc08d8ea907260e9425f8bef1aed014e04c803f117e613c6e58e0d02e60264744403f813216a401f8053008a011c2f4811f1c522ba429c89d8823f014c83b805300c2019401f80990a0e04d46e38d9d0afa2672075d50b18b5014e04c8053007e192436c8519078d014e04c8e2900a6047c01f811b074213f4b7c950b097e03ac03d83fd1b7a04ea075c11b0132316c76183e7005e16a42d68125028e05340a08dcb1cf237ac07582390f420c3c614413b807e0264b7c8e29052e5c0c04c8d7e823f026401f85a90b4e047c2bd8cf2823f047c04c8934823f026401f811b0742169c2d485ab0c2e047c20c8dbd08fa35e465b8b9307a215ec6b2813b039a0c2467a8ca7044e0e4c37083c100a60e9471342279d4e1c7c738411f813200fc08f8cb70af607341d581f181323ae438f8e78823f026401f8579075600fc04c85790ffe16a42d385ab1c523ae47588053026e047cb9b83f50eca12fc64e96f51caa08a44cb411f8132046c01f81cd061238a420e8d870da21b6408f8cdb09be2a64706819d2b7a36a208fc03f01321fbc6bb403f8da21b6401f840300aa126c25e40558bd2011c021856b0f7604d408f847f00aa26546af853b002a004c2d38965136217dc4d0411f826a02642f48047008a010c08d83a10da2190411b82271b7636dc0f8811f1b1612bcad685d283e338f4028811b005e3af46f988f91d5904d63dd85e9008e011402180990b523b0c72a8ea91aee41e207fc09902360e846de85e9008e38f40218051008a00bc3dd89951aee01546c1841b1b6e3abc75288f91bc9015602380430bd21eec4ca8d5f008a16a44ba8969078a13a4ad6403f880600fc02a847f01db192436c809901d900fe32080ff08061b4439f805d0132046c01786390b5216b4714898f00a61a4c6dc8ea9007e0f6c2608ec30d5607c4b3a8e791caa08b409a871d0c0d130608d80991b723aa41ed803f0d2638a4029802f198a32dc4f28b931cce39e41128247026a5a44a598c492b7a386a201c0990b390f162d385a92d490a5e04c82971b410ede04c8ebf0b52169c30b8ec31d721b4436c84d91d5213046ab42ef8b52169c30b809902363ae47618dcb0966047a14bd5c110a103fe2cd80998132017c03080ff078a0a5a11bc043008e17a43dd89951abe169c11b8226852f0a5c07f8e3101310a5e07f809900ca1b4432085930e7e300454f822681ff026407f85e9008e011402186d10db2169c2d4849b0a0a2fec4e389b9137626fc2fb857315d108de6c586c913f103fe04c804700861b4432086d9093608dc2c78bfb0e7e03fc4e3423781321b64368849b00c2019450c42278f7617a402380430b4e16a44e189f3140e2a946af409985de089c04c8a030a3e0edc17782270132192c2c18237080616040e682971af61352201d6af052e100a28fc3b705de089c04c8d790806280cb4644038da2190439f8e6500b90ede11380990da21b6427e96cb07e65b0c27142ef85de026420142ef8132151432085a90b4e185c31c86af13ca01d411386490db20eda113c51f044e026436886410db60e0c60783030e7e38d47b082ee844f0264201851f0132089c2d9d4f313c9147e28f8d6e8b07190431c85b28a3f026428f85830c8218e411b85b38d5213522c1c6d10c8233146bc968d0e7e37f228fc0990da2190431c873f0a3e160c2d385a90c2e32dca2444038c72190435584028b071aac4a7451f8c8218e435784d58c82100e368873f129d0a5e08d85a7052e160c6fa85891d7a36142d98e3e85df1b6c60783011c6a35820f8c0e503e108de04c878083e30ff449d413b8452391411a8e46813315ac04c85930b1e0bbc6bc80e50806015424282c71d0e24344168d650b0204ec6bc811b005e16a402881f1046e315c6ba8bfb28de34a4bfd95ac880702642c98db529b235ba1e9c71b1a250edeae3852085df02642c9805520ea0e3a02ac6410da2015204cc0990c721b44320873f00ba0bbc6628d4885df026436886410e7e18e4af48d32844f19042d386390b52313208fc5a70b5221dc44140ff8e92017204cc0992d86047a04cc59f023e5c1c2cf8099023e192c36d834b05de03fc4168381070600cc73686410da21cfc113805c85df192c36d834b0da2190439f85a70b5235ac14b96af2ec60e0430b83b70b02) (ReplayFast.packedGroup 6 0xe962b484d485e35c3436540738b3e3f54006c00d0f76263c03985490b3e148c17883191a1a127c6018ff11cc202541d28c0319aa142c38a947d165a0b6c6b3821101663f921d2c6410f922e52178c7510b3e01cc6878c0505e21d9462f42f1980a328466b84072bda343c2d986590a921c9c23485230cfe19044f18b971132225c1af82d310061f1417883a50b6e10a40f4825d1ac6024cbde803713a119fe6028cd701420b64aa4947d165e0b6c4c28d69042202cca6c95c71e6e19fc0bf8f7480e7003403987bb8a861af64c78f0080e7263c03943b7876e536448545d98a42438436545818d7a1604485407380e6167a03bccfd144901ce3b48549130a536428b8515247a05742ec807300ee0ffc737946d2b8e2894046894b07ce33f438d82df018e335c6988c051836159408c88b113c6411a2ecc333176a12341c780d9191e5e641f380c70a1633f44858ba30e2e289404a83612e6617643a887df1555085610a86a08f4351b45d1476999161da43a887819a1e317c2d58c048ed333946978bdf18721d9609d94230afd05ae10a83b72e1a05aa34ed1bb0e3e465201fc03f0d391c2601f8e2c859300fc164464f807e193a268c03f09a10fae01f83ea8dff00fc7e646fd807e2dca375c03f2975021601f80848dcb00fc75a46e1807e3a02140c03f05011b7e01f92848db700fc6f340e9807e03a236cc03f12051b4601f89c4886b00fc21a46c9807e236a025c03f009501ae01f806a8d8b00fc43a45b5807e16d2361c03f2b75194e01f97de8c9700fc40745a9807e4fba285c03f106d085e01f8216890300fcb22447b807e580a21ec03f2c0910be01f9362862f00fc9d84313807e1b7a006c00d0b3e1b0c23f898e801b167c361847f08f61204291800d08fe1204284816302aa0c4c594850b062d0c4e189855f1e310c4e3258d0f0b520c62006c43f087a10bc291800d062516b60aa850e801b055400683170a160d7c4cc8b948a1716b405a8b9519aa0c6438182d30abe142a2d6c6590ea200462928cd6801b00fc394850908d2028416c97590022136c36583e727e60f4438a89170ca657cc512871b1a1e335c0068b2e80235b0c458832d00210c4e284877b08d20c4c16c975912165b0c0a285ad07ce477c41f871f1016335c2318b2e862714243bd83131e8e242c31cc25d05610c4e284877b0626343405a8d2f0c722e52361c5090a911aa6332866314f1196e9f684288c9746ec38d871f2386465419782d08c930cb419789588c833c7464f85e1172918e63878e2e8c63169436288ca80930c8c024456d8ada18ca303c0b50f860c622fbcad115ee2afc0e38aec899714c46778cbf0d0a2f9458a870926e6132c4529763058e217c34586b12a8a34f2298c1550a624ffc45385e90cea10ac5e98bfd2ada1a2cbb18a648bd31c24a9c958915ed14c629897fd195516a60aa955d27fe226c41f880b10a655b43a883130276335c5558c5f04a221045978d630fe6118c0f486952e9509fe0aa85b31a1e32b4287883f27fe217c44d8199151609fcbb182c7160a1a2c3588d090be652645ea43179a1a19642f4431382aa19642f484970dda55742d4883d27fe1ed4405889b28262dac2058abb168a02cc2318371022a1a6c15482a30c620c5c18945e982aa32b45bc850f0ba74f04a0944cb952a2c5426594ac8b671b8c3768d0e8b5b0554bfe89d719c916ae1b398648b5320fca0345a78c7e191c354458d86b20d845384583803e009420988ae8b0306fc61042ef85de1af22bec83515b515ee1af8f628af3350c2ad8d2e8ae71d44650456d84220176361805c8aaf58dc588451f86c22aaa282c4e93025137e3b4871f014510b65978c5f19ae10b465044d58ace32ba260d06720d24bba25ec119247a43ca257c7510e96351224dc70b0b19106e74c903888072f447308c2a80df5b0c088810f2d4601bc00d80b70d950f9e1f383fd9f8a06ac0d38f9a87cf53a490242ef85de242a1edc7371c2d0f4e31f9546878b159c42343b7842a394a1d5c9810342069c86941358ff604d47678cdf21a905ae86e8f0502d643ca1d3cbb9128e2d7a1d2cca10cb6335a177c1ad03823b2c7de42bd92d656f411442978ad2159c5dd428b8ad232d211cc1ad1d9d067e11c819f037206b40e08fa2833f08e40cf916b036a3f2211cc239051620948af428b834206ac7d64239833e47c211bc3190e9227ea116c98f16550856b8882150d9508a67418f5c844f0a2cbc4421582425f840914145828a5a12100d053040907c60a88eb283c7622c3fe41d9b0b6078a09dc53f1e0d04d60d08e9e823f15b46e8411b8dfa1bfa07fcd07100103b603a82008013150400440eb85ce29aa04cc6eb04150176385886a80ab0d9c55140539b4a368a028c55713bd00fe028806500c2014c2838051026a00fc029c0510bd2047c2b5805100aa03fa028c05100a600fe225803e80a3026402e8ec300a2014c01f86410c72085435486ab07fa0b2c489405d80a603ac028c0991d72014c01f811b005e0e8436d85a700ba36ec0768ec302765aa4b6182e300a237ac01d8a11140a3374b578e788277026475c811b1b9612cc1778ec3074236ec32085a70b5a2b9cacf871b154e3402076c11b074202646de85b3007d017604c803f00ba03b445f813b1b0d03b604c81d91b0e3ae408d8dcb0966)))) (q (q (ReplayFast.packedGroup 6 0xe3cb89824d01420b6403d88852eb25524ad980e72dea5394bb2411b80ee163c05c84fb09f21acc2f9890d0a461524ad7868b0236066411c8255165e301466b8d6929325184bf54255842614c211cc1990426132c68742138abe158466b41999a8a32fc2b484ca823713ec27c890d047256bc34586b30be6139437187490236066412a827f092e0a2c36a84d72eb21c841c7850d0642084a145c4fb09f2243411c95af0d16190c0359739071e5c4c12696f5277e01ec4c5828b123e020472f428bab7a52f472942558236157c12a8bc519a2526442f888b17da1c8a0ccc11b0dc62f9c69f8b172932216c42f8893111606643918a970642306211cc16306f60e3411c819f1256533213ec15302aa31020f7c6bd131e0a2c21f413587564684899819b23d502e604c898f00ee026405c81350a8636646f4858f09ca53fc29181ef0ea232846988b2f180a343c08c849506e210a45cb89852e063d64a3688b102fa20ccb95837d1b2507be03b8099017204d42a18d9929fe26140f797031eb209f209acde9131e13942918135095e1d446988369180904d621280b48173026403b898f026a150c6cc94ff0ed201a405c86cb2e063d645d1827d92160d6404a409980ee026413e8d992816163ca7f83a501721b2cb8183c5058e537c48543c58d625cac1c7427d80ee026409acd9929fe058c05c86ca813301dc04c940b026a36642a194ff04fa07bc1b0898515263d64749427d826a01dc04c940b1b32150ca7f81ef130a5c0c7ac8e9306c2242c2b28a7e83df1e844c241358e9201dc04c8543130a5c0c7ac84d48133150c03b852303de27b42a1858f29fe04d464a94c70132137c0a7d39d174504d609a84a101320d6461741358cc6150ca7f84a1013204d40a740999b32163ca7f868d25021d14be986d51cda02e436597030f3e0c14180809906fa09f209ac57d06f60f14b81813489bf390c4ff414f829e20e461c44a19b3253fc05c8ba2878b053c2be837b107205f408c8ba883df53fc39b874911c60dec26f83c509422edc60981ef19010f165e983c519c51286a9b84a1112230dc58693610f49137e39b837b07160b1c2c644a191c654dc448933f1a9a2f0c0b585e8887f15642bc442db062504a15ec9890d9505f615e90e9208206ac0be8f932e223bfa214c6ed306a1782212cd2f06d2350a20bc74b0af908ceade86a0832f08cc0cb42398ff608e409a4051878201421d2c77b074a15843bd4403a5fe4bdc25990ae876f19943318a74874f33b461e8319038e2f8a0a7c14f165d0e869e683f10f3a500c25042a981661ed440584630d360aa215fc70312910a2e2ad8f1e84ef15cc64f42558abe2be210ac70f0c610806201831883d32ccc0e38b5c829f2c1457081c715990496059856530261c7c7fd40bf8a2e4fcc20b40a39786333c1088af681373c942b18f6880ef07a42a1859f001a1c942b5947d00ee1f2c2c1814f090e1214346928107621b1436386d30a4218f4941868d0d261f2ca6387370bb25b0c09081232c56026c3ab904d106201d40928021014622ac45680bf0d5608d43ad87bf0c3a0cac15f85cd05c6099c100414fa8fa57b409086ca828b0de4abf40778b3e0034a3e81e90a861c94a6c85171bd201dcb0f923d090a121c0a28255029e19245d1890b06b20d7c6a38565169505160a2864f042909561f389592b8e09542db871b049a289203bd5ed2b8e57b46f4947d298e4f5c33783e700ee12341ff8a250e3609565d1890b06b230dc2b28c1e80ef03941498077018d07a62cf800d28fa37a40b186cb2d86152421f86a081375c34b1584de80e75ee42c1400d80e6167c006847f090a121c2a4849f0742026c2cf800d00e6148c0a894d903d21d2423f825518ce31dc5db8c13076e1bb413b8a7684ab11a4331828b0d0a101c1db858d074e1ad435c86ed185a095454443b7890a121c163837b071a15a40a2890a874f198c2c6873511322244401933f27d64e2a145cbc31956307c376895483d3167c23f85490a2e536424f8485090e148c1458e9303d20c840a294cf1216136c6c784dd2e361c541e8802520da1d24069857b074e066440a8a88874f225c3e28569178632ac3c58b688137167c006807308fe152424f8485090e026c1d0cfcb0a425b0c6e486a08137167c006847f0a9216cc234852329b2145c1db809b192a29240a8837b3072198c40c87351132200c9f58e2114e65054520409b88fe11a474986a9013607a47a387351132225c40187c507424fac1d38c7887432a2c533894714a907a63248428813732b46348bc514fe2be41b081990136094c44c889710de200c3d487c5199a10949a789470cd20e840f495e716d50ede2d98d0f1942335c20383b71d2617e421643b79942198c28f900b0cb654da10ac481071d01ce1db859f001a11fc242848700e6051410a94d90e9213560b5890a8517145c2144073876e1d24039816b8ace0a2a039c0730b3e003423f816b0b3e145c5d78429871e1a7c352891d07110ede039859f001a11fc24284870852051432483b72c5619fc4c294d92b7e3a4c7a38ba2885310a426a8641130a19fe26a8a490aca2f7c67281c71871190691e95bf0b6f0f9c38f91de89ab34c42b28cd6885310a40b5c16b022651f43654429a9b248f4adf83e723be1c7c6988c050f020464749900b1e09) (q (ReplayFast.packedGroup 6 0x58c07d94da88b3093447e4405880a3fec95b8459256910162028ff708ae3fe2202c45b135906660cc9122876b123c7cf439583aa074c03d42ed95f20dc45e242a79cda111a12fc9cb130623b41538408844f0ed400f9724829f2dac5c088c116f103ce12982ec81a7451c95b830f24b5026638885f080ab026402a83c30702034c55083c306f20e0405c94c70e2611943e540d3b03e01a42988aa0813301541c0825f2d860264c0f84c28133053c079809904be148c11380d3302d089e1bc814f01e60e5420285232d86044c0a780f305ae1c941b186ef30d21f3415f83190d1a587c113923d2099101652282c7205a0c621cad4f7058e39b212fc14f07024e741ac8ba284731d4c55a409980aa053c1be837907024e741ac8ba32d86078c180926b0f960b740f5868f27ae5ee47dd4055829e0d6402a80f3029e0abc1b1809904721d4412f97c12c3e2c4a12fd61f197908e658a97c1197d026602a80f3029e0de4157836301320b1c11c87e30fc21ed442f87cf04be095c1529513197632bc739839484bf0b5c58a8b070e0604643f8831b041e1c741ca855715e108e6a8a8950813302643d8935128f638dc3a88b148133026458982572a2632f204cc751162a54f465f4055829e03cc1e18381055e0d8c0ac84050132158ca8287e527fe08e4293805500d214c202ac15906321c0c37185731616097c24e95a300a915ce16b82a50c4e15cc42e849d196515ce2ad94c71a4d149e16b81cd15421c0c3718d1b0a4e2c6211cc159055e08e45508cc30c4e2c6211cd39d0a622e8c27d93d70471158e1ac814e8ab31c3c625409981e6053c1578363058e02641ab87332c3e056416b855904ae4ef43f187e50f6a4ffca8989d714f50266202814f02b20f0c1c087250ac6587c04c45638d1a0df41c08725039a158c3b582399f5608e48d04563a572192c8c586a320d515660ac8a35141e28e451f840b0e1e127437188268a9f0d4c1ab8a2c8a4f156c6e7442395920c62202c14f01e60b5c1b1854f266103ce0a78363080a03cc4f082c70846149c2a78a1509ef1d4c53244238ea62f92079c3c306fa0e04079961f084503ce05a8405029e0abc1b180f2897b11ec98d40f38ea22b2c5f28bc301e62f4a202d4c707860df41bc8381080a108c389961f0f963f4c232c49f070214c427c96e900e61792211d4c7084614c405c80690b3a02d424282c7121a051c0294423a73a2fac56281cd17ae2ef46ef85651ff61c7c21144058ad6531c0a78381273a10142328927097a1c4cb0f8e7f074112f62b5838106fa078c2db84bd058e3f4a25eca6506ae2e8a232c56b097a13f2202c56b029e0e041b1840508ca12f6b0f8fd288cb15ac27e44058ad615dc2918aa1016a0b1c3a98a650c322d0c3328404884702cc1e0939d205e355481342f382b2157c20582f2829f0df41bc838106c602b40a78ba70ea22e920a7c2c7174e2af452b82532c3e2e7434682af17361a2405985652a261ecc3db814f27ca50bc1ae8b3105160e5420483c12c6e108c23285f3174211a4c30414f957a2e6c059939d029e53fc7f9871f200902b61bc80ad07d7531c20443958e221a3439297c70be20e5430783cf100a00fa056c3eb2c3e0f0c1bc83810e4a026427e80ad15be0f763a98ad6815b173c9c082c706fa084405681e307ba1d4c2588b4f064648da1eec1cd14e230dc5aa855106ba493a056c21106fa0e041b183dd015a1b2c2db83e7039a30dc2c48571097902b615780ad0dca223c493871d0399026604c85310b3a53fc3728cf90e662e8a1f5c3c306fa0de41c08363298e4e0420484f70a3e14c41f5831904220abc9ce8c1d0166223c38e8fd88a6301dc2cd43eb8ea20844157939d183e02cc1f58fdb0b1e1ccc7f1451f95be1d4456e44f7954253ea145c23d0515137e18481cc87d7084444786951fc1089e37f83eb044d130e91e8da286130c240c243dd86fa0e048e483dd257244040cd917487bb47247ec81a322010f0e1bc88a906b2010c1c0804117450d3e1ee841d29820f0a0c2ce6519f606146138aa1281633da16ad7591ff906160e68185118d070e34493d0830b399467d868d24d60b545b88cdb03c62f2c08c870f06ce0b5c1a7862306b2054c2bf81c321a61f849e581cb0f9e227418d87350642061460c838f29be3bf21a7c6e303990b566fe84c319ee1a349358bcb19b60d9ca638cf5098633dc5e582d50232137c541834f07562bfa26fcbcb0d1a3b1c2f9958115fd13560a988068987130ca638cf489872bfc05e8bca83870b5c0e1856719f6531c57f8cf510da510c46541c386ce04640e1878f26a221b457f43358986302c1ac8ae50986302c7958c83175a0b5c1b384d5066a1f843e787e310be3204c3594c718f913562618c0b04ae2b92265c7112501130e7958c830986502c63f44c38ea23202250c0770b41109e345928d0f261aaa212c959084d0f1643095810ec606bc15643ab84ae1c2c1088600871b0a749224369858e21ec9ee86c485e30bd408580230ded0a2e93484f684ff0bc44d2425f8ab62c2a12dc98f0c05055e1ac81571fad095612f825a847306ac766419d833a41c47b981b72091067611c8f83033a416a11cc1ab03423dc20ccc4c509864ad208dc4f909f62432073c0770b1e02e427d84f9121a38cc359811b0a86127c29097031886) (ReplayFast.packedGroup 6 0x1040ba89911456141447d417580c614fc1db408b817626ac3a889b080c722240be806300c20194b28850280c702ec030805f008e005400980410086018c03281610d96072c0eb85950b22022c43e814504be22a40cc81532c5e07ac530907700aa0dfc4758c3306021792045c01300be01840218041002a058436581d70b2216540ba808b1322157c4ea4175a0ee010c0208013002a05840238e4d02ea46bc8da8f111f6905d6023804102aa05d485d897c82fb018402f8013014a0da41e181d70b2a16440be81a3002600540b08041008e41dc4b8808b136a26444ea85290a01068e009801502fa058402383c300c2017c0eb85950b22072c05280bb008a018c032872510fa29840a2825f03321c4cb1781eb20ee01541bf81a317665baca7b8274833302ec034819882fb0184032817d113e140a0bec3c300c2017c0eb85950b220da40be84458176263a1e1c0150026010c02086cb02be0ccca4d80bb00be011c032848d0786227c03489c3130e02542bd89308787018400a810b002a004c02180410d96057c199949b00be029405d890b153e02521b4c97501761d444b74199938623c42ec898682fb010402389910a821402079c1bb21b902ee05d817d07020f0c0798047008206642ca85910ab2140429f8733136a011402085690e921df447b41998026017c1e1819908fe02940be8593008e010c26d80f306d2026c1ac83610e660edc4ad8e9311a50da607983688333011c02184db017605f41bf80f30ab206641b4c369139106660238041008615940cc83b50752046438f8938817702ec22280f30082010c47d89c9132202cc2b28f9f023224fa222c0bb078605f407980470082010c03284db136a16fc2ca89910a7e140205dc0130e9223dc05d898c8787018402f81d702f9068e035830082fb0f0ca4d817d0a4614e429f8541088a06144af81a3089d11160be85410a7e103c4af4441808e010c8fc90f3240a1104a2f41a380be3724b59806100ca150c9e2847f088905f60be83c30082010c67c85a90bd21804a6c9077083614dc023804100860ed422081a302fe4022300c01500c217ee085890a8bd315542b4897e8b53017c0098543014a41dc48585690e9226321b4c749138d08a638b850a82fb03cc4c8817d13ce01040e8855311f602cc7e4417d878603cc030805f008e011400a80130082018c032817d0cd611fc4c8815f293659442a189c93006334c47d85a901661a2c50983c11a5a3f7a0bec0f30082264402f8013014a010c49f836920ee23ec1b880b3045205f40d38fbe86d3017c0798013014a0104021836911a60d845d143c380860104365436981e63a4c1bd40f3a81603cc02080150026010c0af86ca81e717ecb0f928325021b4c346887d0e4a017c00a80130032018c032940b0786057c82f95af0b26029428d80f306d23464b78861d29ca41dcb7585e906b235f22fdc06100be075c02080430d960054009940b02bd17a6031806106620054009815f021a24544ab890106463b6a2f2c9c11211176e023804325f644ec26292fe876f011c021856722a24c7c262932c8333011c021819881e721f41db887d0bca25a419a88b712ba176c46f866501e51796331852f0bd217ec2f288e112f63cd441f88688bcb169429786630d021bc42f293a3124117ee0208043130626fc49488ed02321a240598d8d0de117a62fd85e9118a094c47645fb91c2094c45c45e98a5e179412988bb0bfa233a2f2c52f11ca17f447b43b7939622f44be8963076e248c47382532745176e19a8119123117660598047008217ea2acc98d00c601943a48991078621f44ff45378e9a25fa0ccc199224d147622b8f9881f703ec6f0815e8a0310c446e4473a1d606ac0d38f94885714dc67c442781422534189436faa565394a48832d2691065628e851b0c8a1e4205dc0bb0fa902662398b7f0a022d5404c94c715722d0c5c7825706d61a0c16b821116d202cc31982ad16f61ec49ba87ca81332e5c4c78b69013211cc5bf85d92ca22d742038663172e1a142b4850116aa0dbc3ee85591572095c0ca8b8f0b4a4d1c215419584ae1a141b78715032a109c3b186348ab302642398b7f0bb259445ae866316d22e5c3ee890f0ab22e3c1e5868b0c2210941ca84fb01ce166a2acc4070ad214045aa836f0b4a156421545d996d214045aa8b9706de02645bd8d4d114a1ed442f85d916ba176c23f8ab904ae544c15795af0d621a2c7be45db931e2e5a2ecc98f0cc614045aa836f1a9a228c9a885d90b461694bff8b8b171e0d5c34586091d8e294a2ecc4070a022d541b78d4d0ab32294ab78ab8813307344f081cd1ec21a345a18ab924d62dec2808b5506ce046438782d704ae2da434480b30c66206c4148b8f041e0eec04c44738ab211cc5cb45598ab22decb1783631686176c2ec45598a66176c2808b5516860cde0ac849d05ae0d9c2ac872d066d176e2af8b688bb314047758b5488e705542b08ab9283e228c9fe97fd16ed107620e84728b4347dc81181a32281167e22188be8b1306e40d9912a8af704641da43db87b615f213fcdc504fd067636596c3033915e68b591a102fe060c82d8f172d8636b22b9d4e72b261c4c23d44bd897a135ca7f45638e3e459a2abc0f529cd149e09e96c3023a0b7418044c38bb6576a247c3ff12cd11960eb854302c2))) (q (ReplayFast.packedGroup 6 0x4fcca7384db074a111a042cf470cd65c9422184f51de2007c00d94e708c63e0426d83a51209005e0ea847f0e52124c00b972509ea021400f97872e761ac4231c38106910ac623f87290b22124c00b97251c3e0212151c01108c2053c0738bc084a75664b5484a0829f3d1c28485451972053cb5496a31bf636ba0a7c50f0a12153432e814e82530974c3b82b12e72352c6f840118252143c008865d06be149466a40118a1e04a43a8865706be0042094cb950a1e125c55d852d02aa094c5a2852906e2143441f884310a61ed4405879716d6118c059846f08e21a5434d81c9038a0a8c094974a8a53157c5b542538cae168c1298d3716d5143e32e8b790a66143ca09446188c214a40b344cd954a35a2230c461074614ba230c4cd08c214b429785b10ba65fac634452f88c2197424b861a877f156c1df452988c20554379835f0e8e157c65644cd88c213340b3852f0bc2143e4488155284a143c65644cd88c2133432e835f0a4a31a21cdc39b2a49133624b8461074614a464b885510461bd2230cb5f16f2118441f87c688c32de440188d087d73d3497843dd9ed63d7c863431b95be0f74056c51f0c022b3c2f48ad315be1b8c056866d14620c6c56a855b06c254ba18dc0ad0c7a2b7c18d874915c217a4c1185fb01724a0c36a86d303a614841bf81edab8e0c02056cadf0e922b8456883eb0bd22b4c56f8abd023218045678701080e15941e08681015a11a40f684610e362024a1884cc815b2b7c3a48ae10d1a2af435780ad2505180e0aa853313ad0c6e18d85e915a61594568431b955e180c56a831b159e1db436985fb95be147c3a4928115c10c6e56f85fb155e2af41698adf064617a456981190e021d4456e928306c60c6c3e688930bc1180e56f86e90bd22b4c24e8601159e14bca158749107a2b84a638abd2a461022300cadf0a3e17ec346928300aa56ba2fdc74915c117a628f8adf0e92587c57045e582ba05f22edc17323d5132e0c68ba2876f26cc9e18fb8873b085c0274311a57e497c187914e83ef2e1c04c41179942351468781171ac5059e0b3875118ed059e63b816703ee31cc5718c752c3e2eac635831106f2302416b863318c10c469418c7483ef31d463b84cb02cf1d2463c40bd8bd23cf467881c3184a2f2405e81f719de059c54083570ea233b4346961f03c63364c0b8367023244ac02a95af2dd507de67781f719de070c05e8f3d19e21a34b0f97d3062233642d4947d2e122bf40928ca4857f3fac2ac89d28387070c1ce8afd06f2538491782bf17922a04bfc8c5319d50e765b7835f1e7a33c4677837916de2bf45e4832306e24a5464787951ffa02cc65242bf85b2028439483790e224e34a9083b7042e0e7205ecc25017a070e79e8cf0817b2dbc2f48367017a2a04b0887e10f9e176cb0f8cd902320afc67740bd86a6179405e8c6d19da198cb0f868d2fa63b1c66c84690be61c3c65284070aca07b4675860919d22bf42d181c28bd306143a98cee8bcb5f8c2edcced017b2bf405e94c719d5176612b88488b7f107c63140fb8b1e01da009c01301f5109e00984268943004c250439580260e52298c0130a61039e00980e684ab004c12a45a98026192208dc013023501ce0098072801b004c00644258026109205cc013017101de00980768b07004c2c1457b802618b2166c0130599156600989da8a6f004c49645058026185201ac013006913160098a9c8907004c24144998026369a248c0130db1117600989cc888b004c6d9408d80260232220c01311a908c60098230886f004c30242d180260b421e1c0131441002e009800a876f004c22e427b802609ea1d4c013086d0da600986b28623004c4cf42c58026264a13ac0131309097e009831083d7004c4bb41a3802625b20ccc01312b105f6009894a82eb004c49d41458026514a04bc013012d02ee00989368117004c99c407b80262492032c013123d018e009891680c3004c162405f80262442023c0131219011600987b88087004c4834041802622ba013c013004d0066009807a802f3bc4af740158e3e46f2009c0470086018c26d80bb00c2017c032801303ae124400a8017124e26e200bc5650aa225fa00ac05f00ca02ec009849100c2075c023804300c6136c22081d1137205f44bf401380c2017c00a8013011602940a285fb0116019405d805f091a05140ba817d00c601140208043002e176c00c8f9f221a0a84470401980c6011c02081bb0f05005e02f8175028a004c04580a500c6011c02080430136005c0bb8f05035e3b7200bc175028a017c1c08019002e004c00a80bb00ca022c246817d093206640af91b50d36461a0ccc1cb0032005c0098015017612641bc891b0cf21dfc4c8417d80c6011c020804307520ed42628119204e02cc46c4175828a019405d805f01161234023804300c6136c020896112f6270c23681992055051605d80470086018c26d81750aca006400b8013002a02ec24c87511319022e023804300c6136c045814502fa156c2b2897c82fb25ec2af89b6828b010c0208013002a022c0b0804700c6136c0a2817d237643748d78fb5098a25ec0ccc0b311c905f60aa8153128905160098015011605840a280bb153e1114511408b808e010c03184db0176022c0bac9c70ea2270a045c76d0da6590c00a801302be150cb14808b00c6) (q (ReplayFast.packedGroup 6 0x1ec2c8859306860b84a7384dd27661b3c9ed80e10f2a0ccc0e9810b02220e0c16082c72e6a076c04a84030ea20262201c2e5037e07046448f6e83b74b1404c831907be348c34a81da87ab0a5c04580370702595c03d85910b260d0c17094e709ba4ecc36793db0216074c0708549074a5f9c1ea935d04ba56dc040846487ab042c2c88383006e4b1404c808b070201ec2c9829706860b84a7384dd27b603843ca965703a60444b308641017e1b9a1c9c4c11a82161c33a862717a50d0e1c09657276a1ca418994db068e0d142ab86470b4e363c2f588f507a90a5e14b808b8daa022a14bc38101c21e5403d9657276a4f6c01b859103a6042c088838309b2564c176829726ba324c05f429787020e0c2c880372cae4ed403d84d92b260bb404582e10d9e03843ca93db03a6042c0888343052e15240b08081017e018427595b6852f0e041c18591006e595c9da807b09b2564c14b82ed8982350404d8bdc852f150c07083812c9e02942c8807b09b2564c01b87950b264f6c0e9810b02220e0c14b82b1a58a0d7c04c429780da0a5c0df81c105da14747cb429780da0dd414b40bf9e8e292c0368567258a19d2045c3810b264f6cb2b80370b22074c08581110706536c1a296610b4e17a203dc6cd0dba1b4c03d80be806f16440e980e10702092c47e80370dba1b4c9e6808b017f0d1c28a95748117092c01b83810da61d0c07081d311fa022c2c88593021604441c9403784960e5407081d311fa022c2c88593021604441c080bf2866183c30582cf006e0f6c20182b0806f595c9ae94db0436082436a82e10be200dc4228081004d100e05f83812866195a05fc0e10496074c47e808b0b22164c08581110702180405f95930aae4eac1a3839387b6193c158c2b125a102fe300938101c2092c0e988fd011616442c9810b02220e0c1c084db017e350404d8bdf178e2b0c1bb8393080502fe300859101c2092c0e988fd09b61c5c1c080bf02160b1c736824b072a184c16380e103a6022c2c983812cae190439486a30df20c4c32d854900be113232dc72904ea010c1a1803e817f0b3c30b86570e52595c9ae94db04ba0b843488491017e274232bc10b0c9d18069c080e10496074c47e808b0b22042c0888383070258bc9ed92830e864e74ac982cf0c2e1b1ca7182870cae04960928f5b06e201b2092c65b1eb6351c09286008cb70d7c59c46579a82026c05a875117b9193e73682c70c45192e324831929ee1302324c61b0c9207dc1af85888c93468c51d8f5a8c8313d464945e98bd23d1c528825b0e9e0ddc17280988bd313042f485890c6b0d1c17094e68c6339b4316962f2b26350405a8069098202645658ba706d60b92316c3db05ca4a54969871d01310b9617287ae82f305e46be45f98c460f7c12d862716060ddc3a885f88c4f427494a8f4b020a062c04c88670e3e164496642a38546345476f81788c47263c594410b83a60e0c1c0852702164ae4ae382fd0b9222c418086d50e8618761ed806d88e201b40c48f5d1daa06f477f410b82160e04a9083830a4e0f6cac883fa86df0284393843d0af5042e1c095210706149c0e980e10e8650cc9418745273a1b54369960f0c6e191418084bb0a42042c167802306de0a1c30ac6170c3a164c1fd8615037207c230ed7b72dd6392a20bc4171fd9186e3a8861982aa054c61f431186320c4405a461587f6374c7f6869523863edc0de90de8c0b0f6c77443119a160c4434a8fed189d0c4618890610e3e490c18a91288c030d645d343df931e2c8a1c9c73905634b34965909d25924b1c09982b107260f7a2c4c589226646840d892d08b13162447991988bf729443a58f468bd30c6404c98430bf6595c2f445fbb0861e7c2f4d6611a461a5469c44a3823a048425180f70d9117862978e0f1b5606dc76045d383fa583c21e452fab7a14bc4cd45b1828e5c52297c52f00b7035402d95f88b5f49544f59139061e4a9a2d1c7270a361b4c21e454d8802259a297c52f1afa37640bb8ef28a5f416478a81891af914a614e96471f3914961f984b93105143e1fb83b085bb0b74019450d865a5f4401945099e36073225cc7150a05124e2c994dc8117092c0454489814212f223ed0af20b606c48234471a5a244ac0de8ffc88df11bc23881a703563bfcade8f9288e325acade8f5c88df47c48748f23037a56f47df44639fd206f493f4461a55206f47fa4443a0a23c3c0c4919887f73aac17dc2fb036e06cc7c942fb9f5a06f486a42b19f824b1a151c8671b1235f40da8f15031241620acc50f1a05017631981190aca0f0402e414f891236fc042412986d6102c2af815905f61afc35a86bb0d82339a042c59300ed005e3a98cd6802314242d784610022005c287852d02aa02144a18163092e1e6c65c955d237e20f440f81291352029c8b5847d0fea394425c4129ad52417482d878723750216230801108fe094c00b8b290a1205540b1904f0a1e041471c8b6a802f143c296801108c216bc284801730ee0b1cb9c8209048e30c42a28cb90251005e008850f08c216bc284814f08fe094c15181d503a60ac400b80850886191c7f5870d2c720fec02344438e520754158847f04a6110ca04838107060d142c383490aae1b5436e805f09ba00fc1d292c4888711fc12981d50562005c0428f470d6238acb32973b0046) (ReplayFast.packedGroup 6 0xfdc2cb43898a8214fc0b34387817216721c1c74901310e0632c812886e7074c0ea801d0a0a1ac21aec6452f6d0d469ce86ca869f1c7c04c4343a30a1a6c8d94311ac2a603c358430d8a7e02f2083c30d0186041a186cfe701923b4a185d24924e60a7480142fda4ae49fc14e901685db0b5c12b8683042252641e2945485cb12941cf42c986f60382160c0cb069d0a5e29d842885170dc41d542898e4a0b22143c1650dbd0a0e2978d888503134c29240438086179211ec58f01090386070838681ff347c07f42398a661442107c3510f0900261af8008841b152c66340e1803a0e22041c66b0891007607083812506020c00e80be802f1d3400b41f78e9a395a070c01d01063f4a05fce691cca2fc2055c35f10ad022e1ac836114ad020e04181430155020e1c0808b2cae4ed40458383010602fc458838103f20e0c6a081f7223e0e0407083830f2a11820fbc2e701321c7438f81f7061e44dc21b913c83f3155c31a41db96ea071c5a9408b83b602fc00e83830702022c94a81f928664e0491c8211041a0b1c45087412b261b5488f8301023212c43a98d28841b0e04a1989e1003a2a846a741f9817e0e0c1c0808b252a076c00e81f9270248e4108820d058e4d5c3aa874b1aa5083600e84090a120d5c3e041f9817e0e0c1c0808b252a00740fc820f2b26083488f81cd02321d2468e420f85960b1c1c187151cda028414582fd0f5a4a342e185b8841b564cbf485d683f300744a7408b83b602fc00e838307020abc0fc808b041a0b5ca4087e30f6a08f411c820f24d24f8417286871ec22e1211cc0e1047108f60709433270208e66958d40841b0834a199381292a1022106c0e104720b941219269041a253a11ccb4f0e9a2d5a106cd41248a04f4ac9821100320f2c20441f983b602fc041801d07060e041ac82390516149c18082fd16b61b540fc910504221024a19894f058e4a34304820c84730b9c5a7875316a907e618781f7039a05cc0c4917720ba172433041f78e3a1c7c92c843724a5076e041823d03ee07e4173831b003a076a0fbc0bf003a0e0c1c0808b0472026417292691a82539c0109661058e07da11cc323047108f605f838307024a547ad81f9803a0e0c1c083010daa205c3a081f683b72ad42a78755058e2ada05fc3810706007405f81db021622c41ba837103ee0b1c9ed8abb06ba29020fbcaa129dd076e0fb81db1a8107de9da93812cae50cc1b9857c83b703842ab94e72316006c05b81b51fe5022e1c183810a4e022c6a040bf861a020c1c1838103b60b9c05f8c8724d235020edc01d0706042c4588371156a04963a9809882170d9c1b8831a8107020c05fc13d015700749db408381060e041c19093003a0384a2690ab0e3e07342b890ae81070e041c18083070202acb2b93b481570e049c0943307b5022e1c1828a81072ffc0419085061e4102041c30d061640ea03dc9eb0b5d00de3a58b28803b074c085811107060e0401b807b017600741608243047a022c318401d83a600dc05d807b02160e0c1c0839520e6007427c84412b2602ac05f965729b64d7436786d50dba0b846ca802703d6020404140bf82160e041ed864f25964b4c34a8ff0815750cc9ed806927023c2a00ec03700f641cc1ca81d30176042c1c183810b2e0fdc9ce801d2c5e50cc9ed87430e8a564c9c086c70da61914b34851902c6192a00ec1d3006e165c0d1807b20e602ec0858381015600741418e2306920492055c1d3006e01ec05d810b02220e0c1c080ab017e595c32740bf872a00dc2cb83f107ee074c0d1807b20e602ec0858381017e4eac9e694db0d8e5cd409240bf87020e0c08581d3022201ec01b80bb015602fcb77865729b64d74b278012817710dc05d859681074ed40ed844107f20fcc23597350b9617bc1d296eb083e4ccc0418f8483b704442cb80ab034602feb7583a51e9902ae1ef825b0982189c1bb83711809022e1c080e1021600dc03d879527b6595c9da85fb07be096c29f8f8a80f700dc08581d307020b1c02382cb03324a0c2cb84f9086e0fe41f990ef2b263b842d380ab273a01ecb2b8349068a59846ca85e50d9e172cb7583a50a0252942df407b9cda0f6c2384037870200dc03d808b017e4a0c09240bf811601ec01b8381017e076cafb84c90249076e045807b006e16442c981d3021604441c183810df2049439294330ae64e749c0831103ee076c260809908061b9a0fbc2e5013207dc830930083b73d6c1b8836b1ce904960e9810b02220e0c1c0864f0c5902fe045807b006e074c085811107060e04c1486308117074c085811101c20e0c121808b0c6e18ec31e8289050219a4167408b80f6074c085811107060e04045962f017e539c0109661058e0a1c2fc40bf870258bc121807b006e164408581d301c2136c6c783ef2e6a4e743cf80be8117564403d808b0f3e0094ac98243070202fca1992830e861d1483986d30c8a0a1c0fc85210c2902fe03d838107b60fea045c07b03a6042c088838307025984163828701161b1c3a185f88117042cb3082870486564c934807b006e16440e9811101c20e0c1c0973507de0494176407b81160e0403d85910b2600dc14b834305c2539c26e86cf2cae4ed49ed80e10f2a074c085811107060f54b278543014a076cb3080bf2f020e4a0edc3d50702595c14b808b006e))))) (q (q (q (ReplayFast.packedGroup 6 0x613c3948557012e03841bc92692e0e22c400b802102b608240a284df03a60e540d183af06e6053c0f781df10e6182c38b821683bf4b144328318829f363c26d88fd2e6905162ab856b0896151409bc56b017e25e4097401780fa036c12e9705021a0204c2780e12e0e22c41bc95bd012e058400b81d30346150c2cb401789be205c7b08e4f020a18ac00b410d82920dfc12294d50661025e03e80db04ba025c1bf935d29aa26bcb824097829601f406d825d012e5cf4ba193dd11662254b8286730ce2007c00d807f26be0d241a583b3021a0de4b8794471c3a1b54b7581371ea6185c2f88c3304b60f7c07f83bb1c9a09642b480f0826f5bac6d883191866270438e89f107be2e241d19316812f052c03e80db04ba1ca404b8137069221041a58379288e387436786d50d621bac5ed818f186504de070807d2b7a613c2ab80970296036c1bc833f2e0e1e64a238e1d186204dc0a28db115b228240c681bd20390516b8388b1288e052c3cc87292b7a0ccc04a843f09f205140ff86f909a2063c20280fe826f01f4c27814b0f32025c61880db1c3a3654a23926906f256f42ab828d10ca02d409781df0032016427c83f9029e073c08c813683bf07cc021830d0a5a0f7a04bc247012d053e1da80fe826f14cc688412fa2a2498418792c0821f432417392c080fb043c03e88b104ba04bc36a8137069501f612e812f0daa0d2c08781df00f903c65c08be70646351203ec07d04ba04bc36a834b021e0e3cb2386d301e260b46ea8d5b0666253c12d81d503a608c407f80b3029e099470e8549041a0f7c77789c084cb1b4c6ca85190b2e5bac14084312061053e12e982d1baa356c0a7848d0a3201e4b9c906e84631b5412d825d0696591c0f080b301fd07867688f7703123fca07fc98f1e3101f612e812f0daa0d2c087838f2c8e155c1478b9f060e03c4c1682951baa0ccc13385f3048e5724500956920de01f40f0854904b60f7c07f8405131e0f141af8b6a81ff08344e0810501fe0d7c84540ff856e1a6c821812b01fd083604c81810e3e02541ee41e1825e1b4c6ad85192e71067604a843e825f067431c812e83bf610c1c7419d825e2104087813682fb4d7c0be85152ddd04deb83838e825f0a3c5cf8d5904ba60b408788b1060e0be4097861701e204dc0ce8edb0aae591c4c789dd06be069694f911d037a3fca0cecf492542062484d4137821e22c412e982d01e204dc0c7c9c1131e2e5209bc10f11620a3c5cf8d5904ba60b418382f901e204dc38e8aea826f043c458828f173e356412e982d060e0be4097861701e204dc0c0c0990e9e266209bc94f04b604dc7ab90a90952062c974823d25e504de1738dd71412423c77b9647047a063c279412f871e043e078828f173e356412e8dd5305a16640f0834506962164087861706fe0ccc64887770bfe242c2a486970129043e934837f05f21c54087814d2ad2599c2f6410f8a620832078cd591119014e81c8a1f1ede069c20d4047a21e530c0788346807f01ec01f82c7059600740298147008e11041fc84011dc2043c0419788821f01ec00e82c7007e014cb81899a80f700fc00e859b0aee137a01fc01d058e01ec08792b902ca04bc28b803f2e065b0c09b837d174616dc0e6858d124e09ec2404137821e01ec26f9283257200740b48816807f043c097851702ca007416394df257204dc01f807b030201541be85ff0cbe205c38e81690399060600e82ee82d30744b4f8016826f18fc323813704f60bba09bc265050d04be03d8544821f00749ce86cb2d8600749ce819f01d601ec163904d07c235742ba84de81d715e40ce81690bb501ee00e8077023602e2022c1df008a37b4075810f025e01eca6d94d521e21b3c36a86530301043e075801d034903ae075810f003a09b2087c0eb008a0cfc0ad9131026e3c0c2e4837d0066043a075c12f046241140229131030243c40758428846308c4022829fae0e443c1c74231846222c41bf826d830243c2118c0452e0e43c4118826d1b3612da136c0452c0e5702118ce8f2261077e02291312b7a3c0c09bc18903064114b8390f0825f011488b9131025e09c478184f521e209b487d8d9b030104be022815d226208c487881df026e04bc8a597032089077e8989117008a057411890f10756077c022815d22620e3c118d7072e4a10a482241dfa26206040c188591e0643ec73b802d045e451434d969107d25c0c8a5410181de3c4c47440eba22e3e74015826701b60dfcc279125026203ac08084ad1ffe442a080c3d90462452c1f483e5228a10ec89f40eb8ce60404898911729e62f3c0758529221609044388c312042454a075c101179e44c417391171f3a030c13380eb0e3e452c2ca91511562451203dd13104ce445c7ce80c32e0e411489c829f0892036cc2784370ce60aec892813105ce08d415c87bd0eb64e4c03d81df043621c47ad42bba26244e47ce829f04ce030c0a4901305760b0c126824522a643ec34b82eb156d0aee2b58419028a068c1ec9145057611e221bd707208a1124a6a97b9086e006c07e8499029253540b1984f0eda1e62224c429226110de898804f0853062478144038e92547a13bc98f04ed0fde03680e111fe3d3a1f9c019065a22c21f7d5a127b90f56230911e878b32b458f8c68875700ec642439f86fe48ba1c9d78f0762) (ReplayFast.packedGroup 6 0xfec0798fb484db06cc0db8f9c84cb3fec0d7912684c309243a8823e84930c645438a6f038e298a11fc74b155508ee02580ce8463001c07042078f4e004454b41ff834e3be20b4c0e3091501beb54806e81bf02cc60e40c79cba45cc1508fa680f7037c5ec80c717ea587c03d8bf881bf037c3a98bf681bf2fa45fb86e301be2f8409bc0c717ea01ec5fc868d0e7e1b4c3b68bb10cc61d141b18379158e0e5c5d040df979a13a4380807b17f214aca638bf300a22efa06cc0690a61031e3a88bf680f71d245fb40798a6616b203ac00b004e128449384de80e301e403885f500c700641e18e14804f00fc16c800b1fd60d2c358970306020534b9596630b3a587c073400ba816009c00582d903c6018ca0e8075060216a403d8cc7018e0d2cafd86510081031eadf94d91bc501ee00e837f057e48ba03ac06300f601d4ae3827480f701ec0a1813680f7002c298947d05b2018ca0e802703c6502c0058cc705323a4c01f80c7104205a4aee4065865e0cb400c4063804e078c00582d928fa019491780e10976593419782d10906274c00e806280cb0194a05800b05b201ec06c832f06fe120c0ff40d980ca502c00588b10ede1514663407ba9e61432032c00b05b212142d48531116200cc00e839503a6091c4e995c70695018e29885470855009e013806301c6036406f807b05b20d2c9eb95c71bc5018e16c80270696018c196850d2e0e22c2031c07b05b2009c1a593d7001600641f884da804f01ec16c80a10ca2098c12e826100ca018c07281f9059a00641038e6f00660c14013837d01de5482031c2d90c8e18fc03d823b1876018c071837f04620062031c64705b201ec31f80a100c608ec61d8715049201c411f42498c8e1ca412e86e105b218fc61d83410906274c1c796f504920bc4182424985ea1a8211fc2d900f6143400c423b80f608ec0cc94dd071508ee03d8071070a075c2d480e08463191c31f8033048e1aaa106cee51fca0a6c7f7407b80160cbc458814300f60e3a0ffc547198d002e16c81ff0602053418282450015031e5d180c7143a09c454d41ff828e07fc0054209849a38520ffc2d928f214320fcc24908ed07ce0aa857882931c6c96140078292001a0f7c50b00e6109a0e7c3e900ae1594a2041a39dce12cc7a1971b07623d141c895cc82fb116c22b900e82c352cc0599440829f4f14b75413385f606fc0e081b91f0d04860e081bf1f39043e7d981bd21b504368c8871b232d040e76b8ea3253502ae1f590a703163d52036c45b007204cc20e405fa60606f480a40479fce1a6c8014007803a0dfc090806d09ea036cc27879901021194003805f008e1114618405f8ce6073c1348c5902c6017c1a24007824201b43cc984f08fe001c0d1406d829e0484c21837f003a011c087810d288e537424980e3090a11fc6ca92830a1e155c055810307ee01b4560837516090436023801d0219030650480c103123d9a055c06d01563d1a0a7d6470241051672e91808243011c0909013003a1dc43588c3103325654122938882430dfc00e9685008e043c15f83491cda05e4249810d8ee21ac2023c331000f0dfc038810d0242001c24981450b3239b40238795054505160868071048a04841bf801d1926053a090c10d000e0434038837f0926051464995bd2d0a3f3c7f6824d047e0dfc20b94332c5e1d14a108743024218dc32486c70ff10516086824d00e201e4b428144821b0934a79824500e201e41bf801d0aae610c08681611ece124c0f796471b2a05f40b1861d103a1d14c11848d0b8e0d720f7d44709ea613c04092772baa4f7436d81032e3a0f7a0b0c10d0aae08fc122807106fe007405a816103de13d4c2797052b7a020423295d527ba1b6c12e89cf082e096c1c68ffc83df00741bf823f0aae043405a8161048a482cc21807100f2166479f964704de0fdc51e417da7b60fdc12d4161a4da444418a922c821b0914038837f021a166473693db0bf5043600e84f5309e5c1404084652baa4f7436d825d139e188a003c24d048a01c41bf801d000e324c086814f9cda4f743a28622821b56f40868dc90a421b4c24f88d70e861812086c10d0c3623aa086cfed20364662003c331049a323c1bf801d0b32053c08694c321fe011c00d8007016e05847f68ee882c312a434b92e8829f39b452881f90f2a30320a2c01d02f204342498368826f0664a6e410f9ab234642ac9762821b05e45a68e1d1ea233f46e1409f9436486c175929c803f0c6404a92c4802f025c03e825d0e52005c1a48841069609d4ade837906fe1b3c36a82e10dfa539c29b809f003e043412385492dd60e9496292f1021e0262086c25d06961b5429b82750219007e03e809f012e097400b834b0daa0b84a738537108209d41a4837f06f256f4afd821b003e0436ba185492dd607bc726401f81b6029400f86cf021a5cd42a483b10726506a086c5492dd604dc26f839507fe4f1a04fc09704ba005c1a586d505c2539c29b88410d9e09d436e834906fe0de4afd807d0ce6027c248973d004e49a40868209075a10342619668821b56f412394f31862096c0f78144802f01f406d825d2e0a005c0fe81f30476091c03c810d2b7a613c2ab80971bd253cc618825b028a053c6e4817d0ed9053e04093f302c207bc07e8f38828b0ac43be401780fa036c12e9705021a)) (q (ReplayFast.packedGroup 6 0x1a4c687883904b5033612882d9012e01f428695bd2ad22892062c5310153007400b408f803a16441a1408d809a0362040c6d30ed901ce8bc87ab1f69009e05985c4803f102c24e86590782126c41584ce80271c3c19b872b0419003600687e3107e0bca006c25705510026004828f0026136c006962f0006013429880e1027e00740ea81d308b208f43588ff0801b00240098531051e0204001837a8013000c009804d093e48d4290823d00ee18f432287cb003a1abc7f8400384ea004c298800302b6004ca73813e8007056c2708013001a57e414781d503a6136c00188b107e60f24046839e8007004c24f828f09ba1becb2884db2e36363c270800d03a6075400e984f0396056cafc823d02a20ccc026856b097e001c00f85f307ea259c0fd88fd044a000c2e68e932c8e01cc0048027148e1dd41af8aac804f009c3c686e7148501ce0398f47148e15a43ba95390f1a22945198a370ec21e9a039ccc91a2e041c081948f296a2bec797876700ae4ee4a5993cf0fee1c7c482830b04de068a013c4e1001215a479640038026138400681d503a60a3c26d804d066608f400e8007003e07ec1fa89672ca25c6c24f84dd1b1e2cf4c27815b2bf202d404a85df1b02034c5289647018a040c373948f0f1a1df493c83e30005007e358801e80270134b28849f0e4e13e4039833300261c54035850b04ea0a3c0ad815d09c625cc16f85b50df2009c047823d2c42025448580a92f49009e00e8395000e183410c81f5049d004e03982750026135c03984e1066613ec27c804d2ca2127cb81815b004e4f140f5808f0b2a0074c2781d507e6001c7198095031e1572047d6510b3a388c04780952941009e28b859100e6138411e970300261b5419984fb09f20134b2880cd071e03a401380e681d30ccc393809512165e94ae08c8f0d2203a418240cd807e35cc04a890a802701cc27c849f0a1609d40ae80cd0b6a004c19f8d9501c2164464781750715033624f828f09c601cc37c86cf0a161c9c03584e109f20134b2883d12722365411e8591019a039e27d84f902360da4b89838e819b0ccc04a869112161f7cbd2407389f2127c03980cd298e1f2c1e896e91c021b0a066c04d1fe213ec27c811b019a4f142c88c42819b18f43228e3319621094a23824d2891024e049846e811f121424393c50c8a194431e96ef093e04fc27d8199019a023c36a82ff064d03363228651011e32c42478e06811f117464d82431c261b540f340818cde1644c0f404d81ce0134b28808f0c7a4f1411e80cd0d265c44991808116b10336047863d278a594402686370d2649ac13b80ff08da039c06697030b2208f409b8b09273a20ca09bc693009a039c047863d278a08f431b926b019a1644b81965104ee11b4130893307be13ec27c81370b7a16ec0c084c50a6a08b2130c087106508b6047863d278a03342c884c52aa60e3a0c0c1812e26041469281a7208504de37c8617125e552425c85f1079a004a040d765010202943388c7a819b039c047863d278a1a4c03b97072ca2013426d95a7093e2cf431b926b047a09dc1ef80cd07ea187c2fa8181020a591c07f825b08da02cc7bf408f81ce01343499651093e04dc0478b3d1b1e137426d813f047a5dd42ef80cdac8e00745ac408f811e039cb288137309e01342c88595278a607c6cf9647019a1a4c13b40cd8d26107c07f846d228a06f4814408f8d26148cc0f83df2ca20134291981f027e04dc34980cd09f613e40739707278a023c32896ef309e14f400e801303aa0e546f7854d048e079c0218c951e760dec1ed856908e904feb77849f167a136c3ce8596826f039c02686932ca214c4b818137047a388c3538d70826f039c298970309f613e402686932ca2167428b81372e224c8cbb28081014a014c5ac8293027e531c116413f827e0a4ca7284b9073104fec0484c50c2d04de073853109f20134b28849f026e1c4ca6384e307a258a40394137ae061a4c07f827708da52f441940e7809a594424f8727246a148411e863d01ce01dc27c8d9f026e0d4443f41378d2604dc6d6835116a104deacc806b01421c5441d40e7893e148431e8693246a01342c88b3d1b1e136c4f4823d003a219456c81b311d501363499651093e5b0c026823d051e14843e584150e9604dca7387d9003a03dc5d9813f050e02842fa95492692185ca7280e704ea2922073c693051e5b0c11e846d18de039c1ef83db04c20d5471242878d26013424f828f2ca204dc29084150fb25b0c11e813d003a2ecca7380f70042164431e858303aa0a1c36387150c2e356cbb54287a79a16d41fa88fd0df21834440413faca20a3c3e58276826f5944349804d093e0a3c3e58521082a08f4b61872700ee135c0f782770d2604dc23680fe826f1a4c19d95bd07be06040828a84809b5944026400980122e0a026d2350aae5ba402693d681cf0a3c13a4009893e00fc004828f246a148411e8e32801300fcb288bb9178a101c5ea86ed050e00249e29235196238cc2f984692b7e121c09f8cf9026e074c2824009807e2f54b288bb9093e24f411e80e71c661ac42c881d503a60dcc29084db2b4e07ec22c95c717f20544181800916890a3e2ab828dadd214c2143c5330a822f9cb288bb884f70ffc0718018841b0b5c1b3849d26aa0efc24e985483e3083417e40f383e2) (q (ReplayFast.packedGroup 6 0x53d41ea83fb2e521e7c1998145005a44d489e91130d321ac404a402d844a02ec0de81a70256118c7df9019201e40447e880d129e61a64016856b0ba9051611280bb12d644ec97e922725f649fc6ed94f3025600b42b583bc824b052c2a6410b833e013c177401f8132007c3a98308803f02640ad810b038e2cd41c18145001a2ce42748565024a2cec295801f298e2cfa092c09907060514092815b001a042c0e38b3909d24a04c2b871103d22cfc55685a50cce1a0412b9585105504960ad80990216071c0098b408217042c0098b52821700345a5810b0aca2d1a085c09907060514598800d169604640ad9533105620bc42f87d316621c0c9408711167e042c18d949904221c7418e400d801a049426f400d81320e0c0a2815b0012587cb178b3b06c605740e38aad166a00345a0415d8ea22d4a0adc099070605140ad8b49166e049426f80092c3e2cec0ed8b6107022aca0adc099070605145b68b3716920b5ca638ab3167e18cc5b0414596ae2e445a2409f813e365a09fc0131fe104ee13e87490c3104de0b285e0822f003c227831881b3094cafc80a1062d022e04584f714be00242998a5c8117022c533874914c9022e045940b0026298a045ca570116298c32c8a5b107228ba045c08b14ae13dc52f868d14ca00fc37195af14b2198c39a889126c21e9451740d3a00e06f489840cd807604ac19240c789ce13b205dd49f02fa404422f92f88147031c0a2408f86b22784046868d0ea614e4047803f06721f8c9e5885f113a0ca403d866931021aac5fe85f324d62f74b1b8bc2811f0d6429c947b27962274194808d13c21d4c546961f011e332c65a98810516333a047d47b0fc61ed41b28257055e015415294332a26333a046c08d01460c843a9874d0ad602fc05d808f1ad102ee05d856b13c202fc051836b06660dec3a9874d04ae03342eb81e302320d6489540cd8d160f2ca94825f19ae182465086890166154c17b8d62817715ac4f080bf01460cbc19680a106d60ccc1bd87530e9a53d410d868b0042079408e80bb0e2a0f2c2da825f0322045a05dc5d70232154489d40a386660b22047c3590c5102363a9874d1ec20d4c4778cd6810b1abcaf4808480f332d46518c17038e2eea030c013063101462ce85971c663b840a580ba8083008400d8040804b1ac41fa85e30482579482f80250bb9010610b8040809b30f40e380bc804f289c932834f24e9007e385805080270134013855b00f2004c08c849d00c21d4400f808d0816023c18d963b164d023e1b883b8811b307cb1d8cce803f0134013855b00f2004c08c870f097e01843a885cf003e2bdc60f80a306e20de404682d301320b6c0f19104811b127410a86ed195501e602680270cb201843a88acb178619f40598129174e0de4a198bfd0782119c2958bd2804f1d440138bc3004e023402680610ea22bdc03c8de9183d01e61b8867700f102360308751298e333a013c04d097e2a8403087510aca023c066811901a60234a639593004e2c9a069c75100c2023c066804d0aca2c5469e80b30e221a3cb188c3f04ae1352066d4c717f9023e026856500c212fc0348aa10ea2173c1e0808f0a622b2c00e959101663fbc81386972bb640d2047c04d0782173c2b2867b097e2a8403087510232023c2b68b14811f023400e95932232450c34b95db22a9013655080610ea21a4c0478b0d09c258bc0268af70a3e0d8c5658b1505ae157c998408f8ea2023c65a806115421384026875100c2023c5e183710cfa531c60f8ccf014632fc16b82ed019a558a047caa10cb21d440698137009a023c5d3812917c9023e069813701b202cc5508061009a531c38980550e4a1d4430c8163027601ac047813f2b7a51f45a8413f82c61d4430c80b31f6a3e9c2af8697187e515469e408f8b2a56440478733008d04eea6387130a62074cac883a11f4e1a6c7d741378cb21d4461b883919c5036603086590ea250ccb178c371a52095c1b5874317ba1bec108875f0f49034e55080610ea20de4270806901662f741b880d329c20b64548836105a9034e04c84e106f250cc694821106e2034cac8856f297a01dc1db40d39fba4e0c4d194f51fa23dec1748ff480f30b5c46582ed042201e43e840618e960182066c7e300f31a5c22a40618ea2196403081cb019a01e404c835f2826226c3c480d902a2034a06cc75100f20264066806103960364257827518be054c4f1820e81b31d44066865900f20264a09889b0f120d7c03081cb02aa034e4f1819280f31d443498c0500f2317c069857e80f303643a88c0500f2018400e82d92a422104b9c8b2f06fe08fc3ae852706c20acca5a40d98ea2301403c86931416013469880d904ea317a03cc7510d26282c03081cb165e591c07f80b300f201346988bef0aca3e7c08c8c0482370d64acd4079816605446a280790426210c602879706e20712066c6930199040e80380e9a97a14ba073d4bd1f79034e9e5889d02760f7a066c53f07bd01863a886930cb2282c29884e501a61ca40738d0f09f213ec0748d45092e040c05082d9097a1344b9c850d0eba046c44d94ad047e09440308d630c420334ae184cc823705549ff979501fd040e29f85b30132278c21640e98d26282c00480e78a6202e41ef8c471b3214fc0a08b2128da33e206cc5ab07bd034e3a88c5f0cb2) (ReplayFast.packedGroup 6 0x20443f58773015e001404e826704e209cc784824301ae036204bd6c302ad024602d96c32b7a022e0bb815680f7016c03d407f80ea253a03dd6c32b7a3becb03946c80d315547a34035806a179c0f740658d62077a028c0d5016e006ca73404b823e03b2019c03f129d004627f800d8b220044032801d00660034025814b0a0610042ca8db100a20fe4b3381d500f62fbcb2380690a0257046328c1d083e0d64069407b832a14bc28080fe80a3058c80d918523261f5c8e0404b801a00740a58e430a0500360068009009500360068011027d012e2c880330022058c2ca83730df214bc09b84bd015900ce2c88595003a052c02580511c861ac47f583950a06091c0a780330cd60a42034c76d01fa057c02784108097004402581cb00d2004c399853f185632a4acd8b0080d301ec034853f19c21594654407b8026065a025c59100965944c0f82770a7a0f7a025c53306190046025800901ce0042019c05106e6113c11380828023007404b806500f622c42ca859103aa012c004801100fe03047d08125021e1ca486492c124560ba404883730df212f4097808b006655b459b4091802608da03fc6b101ce4ccc96087d7251d01ee008804b001213e41ca801d012e07542c8859500ca052cb81862501225bac03f40118096002427c839503aa16442ca8065002257e4b6197030122006cb7580b701590046025800909f20e5400e80970b22165403288b1029a1ac41b9861101823e84458810f013e01ec0198561002100ce7998032813f22c40ac80330ad20e0c6fc809e82b315840088159171a081c6a88d630cca039c24b87030fd9053603288b10096002400e8097021e004c35e83df016a05542b084972a762aa45ca8665047103060ea814b0802259c1ca82471dd9012e032804b1162007404b810f066607542c885950296140c2008e43029a03042788bda829b067418c8a511dc501960c0801d03aa0dfc0168007065a01940a684f907f2390c025813f012e48bcb2b83d31109060642784ff0302052c9db86b106fe58bc4a741818296598a0becf9122060a74888417591620dfca90416f802e01d208dc0e1000e0e2a040c0810e7d043e1bc802c821313ec27c80a10e520b6400e970303f212f415e410393de3a6c831405f80be44e2076c439240e162c99340e78a7e14cc0e140d9807e0b3a066ccf9299e0252056ce4d04da043a04ac09522d23f1c0db9206812b382471d406784560332030c095039a0184009831900ce00b4a63928106c634a437d8de9186e2f741ac857f0fc61ed458682570d06084418f81bd0559019e030816b1a61018604a81cd00ce0d7c1b0809900c22a42033c095039a02b40e580b900ce03b408140ad812a073407680ad01ce02e413f40adab22402204acb0d012a023c61b409581b2175a030c061039632d404a8d3102d62c3408d8c37108205443838774812b32d403081e3005a0de41b1837f2b2230dc5ee8b0d01da0d6412b857f0d123e447f987e3061e144a030c06100ce02e41c580951a620de461b80ed01d20d648034095996a1a140b58bdd26e6228c9a8857f186e01d44c740678a7e338a030c2c700c100b600994332c5e4a0c05a8175063205f4033823d0172564c9ed8fed159200b41fd81f1015a5ee404a83d7038e02ec6544067ac5e50cc0098175250605f418c816f016a0424299818100ce088cab397291fda406c8d44181964a2bd42fe8b0a815b058c80d80a31c0602b4589833d161505f6ac8838a82eb007494180131bd258bc7f680b902de05d491e970d076d05d69ce81630d5905be3a187450da621e2084cd11162632f402e8d3a820301d408440ed961a02cc65a40d9a8162782024cc1300921d2460a40499732012419a94c708120c6c603805d84221a0c02e404998261d44b0f8c108067036400e8d4500925ce416c86bd0ea6002c7f58d35245e0d2c1b9837f116200cc50b8e930e7503665f38c4106b20b241bf816304fa0d9c8cc4049962e001c5c080e11a8a17cc1b18be70d7a1d4c0248d351a7e184430783948097012c0ea936680ff4bc48df81771ed90166b81823a8097614c0a1801d01b216542c8804b01c2001c17a806507f209ac02c404b8b22165400e80d9009616c403f404b82860dfc00e80d90b221654025805900320246afc96a901da0b7202cc62508d5012e0a1804b2e1a007406c876d0b2216543398097020202440ba801900b20fe420090ef2bf25aa4bc3826904f21934213962d0bda1c5c03483a7084614cc255816e82eb007404b837f06f61c94b5480a10ba5036645f944d1c3a5c34a23804b0286571cafc851b00465bac2f0852f01b2578c14086b10ef214040b7ccbd1966156c726407fa6d6114c03f8284801b0034b17415d82de061c831414d8802053400c415b88e616820abca6d02ae06840ff41579e0a066c78b41459b460e74648412d825a06b40dc915c825b47840d09198825704e40968f8e801b04ac9358637298e587c3898725003a0de40e9837f279a0e8406c800d1b1e569c4f48301028a004ca7b400da98e04ac1bf871303a64f3492e926b074200249e395fd03aa0de400e86472c3e539c251852700361be400688950b820d7c0a2cf6709820c62095d61f00260c642c8981f2b220de456480b502c60134299815709563072016d38312820884111936d2702)))) (q (q (ReplayFast.packedGroup 6 0x52403280d5014a001c7f98fe71f5608d40d98f9121fe04f47bc8493005604c40b88f89008e400c769857501b65e8c70e9001200a009438f803d039d01960a491a101aa029429180070292054c804929f007206bc89990ff027a111c853801d0926036c015813124f23e249738e1d03ae08d434d92ed00ca04d438f83e90be6314404c839b279d035606a81492b7a038e02d844681ab007407180a501aa387400381492b7a016c0148f511db62d342b8871f027208d40e680990b26045402e81351932044c06881cf1d8a087446640e3814a56f40a480410b26007402d814a814b56440a680410b2e038cb54814f027a004c0488157014a006c08e414f8082053c056415d874a04ec34e414f829e165cb758159802602420abc14902f1053e393851b246a5d2436686d30da20e24056414d801a01020a5cc990d362d320a4c14b000e004c01f8e6d1a8e03847ad9591016605340a486d3015e0dea0a6d00d0c5e157c7da414b80de40343178d470abe15e20a4c1490a4101261ac804880df01bc0a5986704661b2cb158034829701bc119964302960e2404a414b8a62163c00483868293146c21a8d5a828314fc656403182de00c201fc03f0061021e04380308107020c0184101820200c2012c025006102160428030827f0afc018400b801600c203ac075006104de1888030826b0dcc018412fb00a00c2045c08b006104a60ec8030824b417c018411f851200c208acfeb0061044ec168030821f141401841099c6600c207fd871006103eec1c803081db390c01840e9996200c2073d877006103965e0803081bf5f4c01840dd875200c206cd5af0061035e1628030819f0b0c01840cb833200c2060d763006102f6b0f8030816b4a0c01840afa50200c2053c6110061027e3078030813b1a3401840978cda00c2048c47f006101ce357803080bb1ac40184045807e0112026d119230e06bc7f74045802600c60228031009a157c039805d02521cc439786b6811b1cdc1d2408b807e30c2018c031195101fe20982e480bb00c46154035806a0382022c319008a02d40188ce100ba01cc1008c2b005a0d8ca638d0515920a2c176835306ae17cc5528b75049254ac67f40738062017408783de80bb00c44f08184809b00c45804045806202f4004807e806b01541c7403186321d4c018898f006900c626f810f009a017426f80451a22531c693853f005a0d8c3768c3506b20d540a987e7151e1ec4585825710721954331865d066a34842a1840f2c861db407488870f3e03f43668cb324ce057c02780b32a263f8c2289025055e174401885c32065017603980b50b560c6ca638c1d00ba1022039c10f09bd011626f810f00e6156c26f802d06c60554301884327fe1e5c44d8045063602d408c80df0391011629586ed06b20112039c4df005a0d8c026810f186a2c2c1ac85d8808b557c4244035806a350c02686071a5d00d60268d2f09be1c9c0398333033a022c16c853f165a02d40f18275283a0dc408c80450172145489d837f2e0e00d2045cb95009a34bc24a84df0a7e0d7c082831909d20a5c64f85431eca4292039c04d1a5e31742d580b4809b137c039804d00121af2039c53f016a013424b80732fd6102c2af884327fe1e5c9e588a72a7205542bf8c5d165a0dc40598259022a07141dd8113039627d426d81f32eb25c0c5d1817f083501ce026898f19a9013626f8319016a071c00480b50632531c2708ac9009a037c2048c1d02c6406c2af821100e501fe4f084de80e301c413d405980fe016480481a925a101fe8f08fbd038247aa035c817011a07da02cc1ad3089015601f8055129e0164019801d00fe1284072806b05b21434167407f80aa04fc02c803306fa22c44de88f50212140a035c01300aa3fc202cc03300aa0df4009825b131e01641ef807f055601ac41c8c5c80d701ac458407f84a204fa02cc013063201fc019837d003a01dc250808b2bfe080c02c408b89821ccc3d18149257501fe02a894e80f722c41bd406bae062102019c07b002600fc18c803300d64ae402a801d08062e8a03dc03300d60074146403380aa00ca035c06b21fe004c1be801d007e41346d189f70632037403b871d028228341258401003101ae009837d003a00fc18c806b2b32128403b947d1642040c724817b02ba158a035c01d1b5a413202cc055027e1c643f982dd06fa5482020c041283653cc4a996c300b201ac26f85750ae23aea035c041027a506c283405980825b0ca0d94f312a63a8426f905d0b0a3a72020d41b003a01041bf806b019e15146b6854b0d9a1b5c36e86d30b06129c13a843d060201ec03f87f500b20a9a03fc27506fe0044a79941b003a019403f837a810f3fac345870880ff531c940861e80f701ac6b684df0a8a09d42a8855300f10106020806b889614bc05640419ada151413a80cf0d9a1b5c36986d10022152c20780410b060074ac8806b01c6036c02c85891d6e29a2035d87d01c1016612a8dd4809756f409a86a1000b016cade80051336021c077815f257201f4adf859d0096293ca96807e800b52f402d96c32b7a0014045805b01f656f402c816d014e137a002c05b2b7a02444d4809703064594ade805b030627f403d8005004701dc26f40058196060cade81472dce01ac011828122c6131c22b82c122c25e3c20c96fb1026) (q (ReplayFast.packedGroup 6 0x24411e83012d86012c0568015001d012ea3e80018056011400e8041001a000439e801301b24f1a000c02b0daa01141bf83012d86583c171801d008207540e9800d0026045402e804b041207ec03180ff01ba136c1ec83a5043e461c86e91b522f2465434e80d10002019a025c02b0daa01141bf83012d86583c00e804103aa074c006811500ba0d2c0fd84db02ba0e942c691a0805701141bf80490056028400980af087a01ea015c041008a0dfc00e81d3001a00440888379004e00ac82b9191233a0b9c1c18f46805701141bf801d0022009c1bc804b0082074c088823d001a15ac032919b234245fc8c5904f009e034434d81390e3e08d40158a29039d0196022837f003a00440138379009601040e98111047a00347a3806d009e461c8be8065209501b68da9055231e01962b082e706c22932027d5fb01a20fa434d811500ba0d2c0ee8fa105c2539cad3808d20b643748bc9195134e00ac033404b808a0104006859702b2011402096eb001a0dfc8dc91bf23261c7c00980af042635142b48cbe80930114020863b0c861c9c024804b001a01541bf8e0b1bfe004c38f8073012202140078e0e80971c9c39287290275012639487270e4a012474a8e1104fa054c1bb831a80931ca439387250276011470281c12b223642022c041008a190c6fb80550092004c06c40498e4e5bac2a48e18808b010429880490d960104022809529fe0024b75801301c90116020823d00921b2c24480110092067c02a86cb008a0d2c0098114809308ccb61804a808b1b3c25e4041808201142a283c70a5e0252023c37f0a4d011602280410d961c9c0254045808a03e42194045b0ce048a01ec34d0c8e18fc00e8013010a25c201cd0af20b606d47c14033826603ca018c03300a5005e01c805500fa56f4054825d006a005c365834b05c2533200bc031015200d46478039002e015403e95bd04ba5c14a6782452e5a0ff4062857109bd00e6054801301f500de2ab983f29cd005e0228de9006e005c03e95bd0026039c93480391f9247548e6829d102d00e60e884de806f005c03e95bd01d6004c12e80ff00620e3c64780cf2e5a570404884a08067132c67c40318026097491780550061009e00b8034804b00441bc8025004e3c9c57c402780220de4012800300aa008c40b8055006a49e494f9009214e003411a8131007202c401592ed29661c7c1ec83ed01320e5497a82470dcd000e0138af30ad2159c2b08af100062bba013caf90aca154c2af8b0f163a002458b402580220de402a8023004a009c01a80170066159405985530abe3fcc7bc80f1006e04145c2800316f900de6728009030900ce0e58b6b14fe00cc0a881412a4a226c3c4948b195900ce13a8cb9198200340aa8213207a4672013c01106f20154011877d201249a405986e716d50096008837900aa008c3ac8035004a1df493486e70705009600885550ace15840128027020a3de40db81bd209e155c81f40278ace009c0148003194500a62b08f30804f15540c2402596c62d940048b668047004401a80171e8e1d34527800d148e007c2b480b31ff6008c1a7902e80473fec1738f82803f0d7c1b08a2c8023008c01280073086009cb2380111d1a3d6c6a380b30aa63fec7c182e7003d004601384df004a009c009802300d6506cbdc80bd0aae00441e7809b0ea60182013c013004e00cc01280232c8e610c3cf81630052009c01281d5003a008c3cf816309ea613c6e480d90122022c1f780828053011c02f4027804a00cc0ea81d3003a008cb23800d0ad6610c00397b90f3e058c2a1823d309e00dc009813500ba3b14b9d80270052259c04f8c4480533e940838029007a01241f1804f1f864f3ca5994410166230a027c3e30052424494f929b03c23d040369296809349cc1858d23119228b201bcd5900260302019c025003a008cb23984302c639b47ad80330a8608f4c2780491ab203046a380b308da3dfc0c48ed8806739b401181630066608c01b8096806700940118163006639b400e804f052a273c1bd404f804a008c0b1984f009e03f43b6405f8156034c02f81bd24dd017e7bc818b1da5016602f8121206206ec8a8404797de03d424f81ea806708c4012c025004600cc02c802d1d1a074402392b91eb65a7c6a34059804a0e2c011802500664ae41b696a302160bbc07a8092808f00941c5403b807e0e2a019c05930e62034ade80ef0b0100960128023006a533c0198ba328fa2132019c02503a201540118035299e004c8878e6d297a014c0c68189019a5e6ca6c80df1885009602a8023006a533c009910f004a058c01994bd1746014c746818902fe1db4bcd811f188500ce02a8023006a533c0098033221e1e7c7368fa11b822e8c7d495bd1216308401d81a71e4241948e28e630192049c11793cf28fa47941f4971323cd00ce0118035221e00940b1805d01d2146411e84de804b058c0b286cd0da614540a24023804600940378545008d008e012804700ca01dc11e802300265c4c02e4023804a0524019812d004501960128034804700940a491eb004a008c35095bd01d5008e0e88047004a56640114047804a05244cd8da321fe56f40814025803a052403280a5000e009401c81b7037a462c8bf90d3046a030c87f813d209e124c01581312336116c2ba869b28820fa40a6919c804b) (ReplayFast.packedGroup 5 0x14c400e86cb2e0600c400ec0012dda14c200dc16300890066001801582c60002007c0a7013e0062001c09d00061cfc36a8de9005a003c0e9837f000207b4008400f800600fca6380bd013a020429880ed29fe27b46cc8503024a051c2c7947d00a60654b77839319f257040ad84b502ce1084002d79b143a069c0d58ec8800702743c88433016a02f426f8005013a003c00a80d7015e1b5400189272b7e0f9c2778753011e031c030400386fe5c1c001401589be0014057803f0da615dc28c840f021205a4074400f817a48f2002c09d24d613f2001c301002100060008003036606dc0228041001a0074009800f000a00cc7c68f9b06fe04ac7c78f91046a1c7c00a801104ea37a4062821306c22a5200ac56b05c60cac3ed88630eae15a40b580090051003e00780152d86000400181b9036e3dec0b98ffc802b5b0c0208013008a00740008003036e0dfc023801104ea009ca73801b01ee5c941a5863f0c8e021406c96eb0505000e022804100065b0c00e801506fe00840ea88b104ea37a4a73801b01ee02dc1a580130c8e18fc04280d900465bac9784021802a000c0228047002100560018001008200b400a8011027600240f1401580065b0c000804500a200dc01c826304ba05c4b928edd036a3d72001c001000600ccade8015008a05c402d847c802b3c140d88f5c800700040019133035e4024ade80e300890016ac88044800701141bf801d0082000c000800504ca013411a871f027202242b5801302ee05cc0bd80ad047a00840d780151dba3e0c017859f204500860448f9f1e0a451c82380c307d2167c8a0802f02c1005611a8139035e40ac1f480d100ae046415a4005800205dc02495bd000205cc0028ef4800700040228041001a000c8a681af25da40bcade81771ed5000eb618041008a003474e4001802a0004001803300b6011200ac001000600ccade84430002000c01995bd002a06fc77c90370312162200ac001000600ccade8f1708fa06248d04003808a00040078015002201040ea80371de2539c07b96c3005a007401e80130252028c0014015808a0124b6181750142003c02080012b26539c23d871529ce0084016801d0a4e597c05183db2a020c6a007c05100890006022801d00820dfc0008275002202842bd836f0b461b4c11e852100260422000c02b0daa011402081d500920004008834b0c7e191c21786d500220d2c323863f06f20dfc00e8013022a024404296a92dd6008c8cf400180561b54022837f003a01040e9800d2c1e000411e80710026024406580e903fa003caca9193021a045a007c041000201141bf800d03a600ac36a80710026))) (q (ReplayFast.packedGroup 4 0x1600380030036000403b823d002601d400292b900ba5c4c01a4005800e000c00d801300ea005c000828f02ca01dcb81823d02a2014c5d1818902fe001401f9765010e002a003c01300760dec0038001002604040a38530800f003c0008013007e0e3c03a8c91191e001a007c0030029003626f806b00260062005cf47003e291c3828774801300241bf800b11665aa400080130012591c1bf800b11660092005c01700120dfc02a8de90016074c00180012e52155cb2384f50026571c03d820b026a008c11e805e8017002c0a195c70001002e000800924d237a400b8a9b017e205c1bf807b00160034004837f00aa4d7c13a96010aae0d6c0d2877d02fa0c3c0de8fda801b53ccb9482048013004c004400b81323d847d84009807e03841c5811b027e48ba003c01709e1000e00e80012c8e004c001800700122fbc00685930122002c1bd8020801b001c00480a1003a0004b23800d03aa074c009803f00061c9c2cb805d0a2a003c11495db0f3e1c5c62283131b9a0f6c05d8079149217dc2b381f0800f0024009801d03aa0004008801709e204bcb2380072e0e00fc5f7802700ba164c1c4802500b1009e00e800100260754008801709e204bc0e9803f021e585c00781372bb601fc021936d1dd900861c48058803b002400094bd0172) (q (ReplayFast.packedGroup 1 0x37a4002400380120006000816300060032002c017000e004c0008075006a00fc14f94cf000a2e8c0298a4f00d2007c0bf8fc90166291a003d4bd0001) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36500 : (runProg 6 (evenMask 217) (s36500,get4 s36500 0) p36500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h111 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36500 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R Z6994 u94 94),(R u1 Z7 1)⟩,⟨Z905,Z4692,Z7477,Z905⟩,⟨(R u68 Z1864 68),(R (R Z5503 u91 91) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2680,(R Z6254 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),Z3854,Z7096,(R u65 Z206 65)⟩,⟨Z1103,(R Z5149 u106 106),Z7665,Z1103⟩,⟨Z2071,(R Z5677 u124 124),Z2071,Z2071⟩,⟨(R u53 Z2818 53),(R Z6542 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z4260,Z7216,Z440⟩,⟨(R Z1337 u94 94),(R (R Z5273 u87 87) u106 106),Z7789,(R Z1337 u94 94)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5776 u106 106) u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),Z6758,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4533 u103 103),Z7334,(R u14 Z665 14)⟩,⟨(R u96 Z1640 96),Z5396,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2469,Z5998,Z2469,Z2469⟩,⟨Z3424,Z6897,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7012,(R u65 Z31 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4719,(R Z7527 u94 94),(R (R Z968 u87 87) u91 91)⟩,⟨Z1942,(R Z5541 u103 103),Z1942,Z1942⟩,⟨(R Z2718 u124 124),Z6318,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z270,Z3881,(R Z7131 u94 94),Z270⟩,⟨Z1146,Z5182,(R Z7695 u94 94),Z1146⟩,⟨(R u121 Z2123 121),(R Z5706 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,(R Z6618 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4336 u91 91),Z7242,(R (R Z544 u79 79) u91 91)⟩,⟨Z1394,(R (R Z5300 u87 87) u124 124),Z7828,Z1394⟩,⟨(R Z2347 u111 111),Z5803,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3072,(R Z6783 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z709 15),(R Z4568 u106 106),(R (R Z7359 u94 94) u111 111),(R u15 Z709 15)⟩,⟨Z1712,(R Z5425 u91 91),Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6070,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3498,Z6915,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,Z7044,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5072 u87 87),(R Z7585 u111 111),(R u68 Z1006 68)⟩,⟨Z1966,Z5565,Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6386,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4167,Z7159,(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R (R (R Z5212 u87 87) u91 91) u106 106),(R Z7727 u111 111),(R u96 Z1219 96)⟩,⟨Z2194,(R Z5731 u103 103),Z2194,Z2194⟩,⟨(R u57 Z2927 57),(R Z6692 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4380 u103 103),(R Z7269 u111 111),(R u68 Z581 68)⟩,⟨Z1487,(R Z5323 u91 91),Z1487,Z1487⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5832 u124 124),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R Z3259 u128 128),(R Z6829 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4606,Z7393,(R u15 Z725 15)⟩,⟨Z1782,(R (R Z5460 u91 91) u103 103),Z1782,Z1782⟩,⟨Z2601,Z6134,Z2601,Z2601⟩,⟨Z3550,Z6938,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,Z7070,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z5096 u91 91),(R Z7627 u111 111),(R u117 Z1067 117)⟩,⟨Z1998,(R (R Z5653 u103 103) u106 106),Z1998,Z1998⟩,⟨(R u53 Z2760 53),Z6462,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4212 u87 87) u103 103),Z7189,(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5234 u87 87),(R (R Z7751 u94 94) u111 111),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),(R Z5757 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2946,Z6733,Z2946,Z2946⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4480,Z7299,(R (R Z647 u78 78) u79 79)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z5363 u103 103) u106 106),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u15 Z2417 15),Z5859,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3337,(R Z6860 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),(R Z4663 u124 124),(R Z7444 u94 94),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5482 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,Z6202,Z2648,Z2648⟩,⟨Z3593,Z6965,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R (R Z6998 u94 94) u111 111),(R u1 Z18 1)⟩,⟨Z914,(R Z4697 u124 124),(R Z7486 u111 111),Z914⟩,⟨(R u53 Z1879 53),(R Z5522 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2693,Z6270,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3861,Z7107,(R u65 Z213 65)⟩,⟨Z1115,(R (R Z5154 u106 106) u124 124),(R Z7675 u111 111),Z1115⟩,⟨(R Z2077 u103 103),(R Z5684 u124 124),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2822 53),(R Z6554 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4300,Z7222,(R Z487 u78 78)⟩,⟨Z1342,(R Z5278 u87 87),Z7797,Z1342⟩,⟨Z2295,(R Z5782 u106 106),Z2295,Z2295⟩,⟨(R u57 Z3012 57),Z6767,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4541 u103 103) u124 124),Z7341,(R u14 Z669 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5404,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u64 Z2473 64),(R Z6018 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3456,Z6902,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7023,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4727 u124 124),Z7550,(R u4 Z976 4)⟩,⟨Z1948,(R Z5546 u106 106),Z1948,Z1948⟩,⟨(R u53 Z2725 53),Z6334,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3886,(R Z7135 u94 94),(R Z279 u78 78)⟩,⟨Z1153,Z5189,(R Z7702 u111 111),Z1153⟩,⟨(R Z2131 u106 106),(R (R Z5713 u103 103) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2906 u128 128),Z6638,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4352 u91 91),Z7246,(R u4 Z551 4)⟩,⟨(R Z1419 u32 32),(R Z5306 u87 87),Z7838,(R Z1419 u32 32)⟩,⟨Z2353,(R Z5808 u124 124),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6788,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4574 u106 106),Z7366,(R u15 Z713 15)⟩,⟨Z1736,(R Z5430 u91 91),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6086,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z6921,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3763,Z7053,(R u4 Z148 4)⟩,⟨(R u68 Z1013 68),(R Z5078 u106 106),(R Z7591 u94 94),(R u68 Z1013 68)⟩,⟨Z1971,(R Z5569 u124 124),Z1971,Z1971⟩,⟨(R u117 Z2747 117),(R Z6410 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4177 u124 124),(R Z7167 u111 111),(R u4 Z346 4)⟩,⟨Z1224,(R (R Z5218 u87 87) u91 91),(R Z7734 u94 94),Z1224⟩,⟨Z2210,(R Z5738 u103 103),Z2210,Z2210⟩,⟨(R u121 Z2931 121),Z6714,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4396,Z7281,(R u68 Z589 68)⟩,⟨(R Z1497 u94 94),(R Z5330 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z5839,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6837,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4620,Z7412,(R u15 Z731 15)⟩,⟨Z1793,(R (R Z5465 u91 91) u106 106),Z1793,Z1793⟩,⟨Z2609,Z6153,Z2609,Z2609⟩,⟨Z3570,(R Z6943 u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3805,Z7074,(R u68 Z165 68)⟩,⟨Z1081,Z5108,Z7638,Z1081⟩,⟨Z2030,(R Z5662 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2780 117),Z6486,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z387,(R Z4230 u87 87),Z7193,Z387⟩,⟨Z1302,(R (R Z5255 u87 87) u124 124),(R Z7757 u94 94),Z1302⟩,⟨Z2245,(R Z5762 u106 106),Z2245,Z2245⟩,⟨(R u57 Z2950 57),(R Z6738 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4496,Z7303,(R u14 Z653 14)⟩,⟨Z1566,(R (R Z5370 u103 103) u124 124),Z1566,Z1566⟩,⟨(R u15 Z2421 15),(R Z5867 u124 124),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3352,Z6872,Z3352,Z3352⟩⟩,⟨⟨Z864,Z4673,(R Z7449 u94 94),Z864⟩,⟨(R u4 Z1836 4),(R Z5488 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,Z6217,Z2660,Z2660⟩,⟨Z3613,Z6973,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,Z7003,(R u65 Z23 65)⟩,⟨Z935,Z4706,(R Z7509 u111 111),Z935⟩,⟨(R u117 Z1907 117),Z5528,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2699,(R Z6284 u111 111),Z2699,Z2699⟩⟩,⟨⟨Z225,Z3873,(R Z7118 u94 94),Z225⟩,⟨(R Z1124 u94 94),(R Z5162 u124 124),Z7683,(R Z1124 u94 94)⟩,⟨(R Z2081 u103 103),Z5693,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6578,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4310,(R Z7228 u94 94),(R (R Z492 u78 78) u106 106)⟩,⟨Z1352,(R Z5287 u87 87),Z7808,Z1352⟩,⟨(R Z2320 u61 61),Z5792,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z3036 121),Z6773,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z674 14),(R Z4552 u103 103),Z7348,(R u14 Z674 14)⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨Z2493,Z6040,Z2493,Z2493⟩,⟨Z3463,(R Z6907 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R Z7031 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z5059 u87 87),Z7574,(R u4 Z984 4)⟩,⟨Z1954,Z5552,Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z6342,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4122 u87 87),Z7146,(R u15 Z290 15)⟩,⟨Z1183,(R (R Z5197 u87 87) u103 103),Z7712,Z1183⟩,⟨Z2149,(R Z5718 u103 103),Z2149,Z2149⟩,⟨(R Z2910 u128 128),Z6658,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4356 u91 91),(R Z7253 u94 94),(R u4 Z560 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5313 u91 91),(R Z7846 u111 111),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u14 Z2357 14),(R Z5815 u124 124),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z6796 u94 94),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4580 u106 106) u124 124),Z7383,(R u15 Z717 15)⟩,⟨(R Z1760 u106 106),(R Z5448 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2572,Z6102,Z2572,Z2572⟩,⟨Z3538,Z6927,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,Z7059,(R u4 Z152 4)⟩,⟨Z1023,Z5084,Z7599,Z1023⟩,⟨Z1975,(R Z5574 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z6426,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4186,Z7177,(R u4 Z353 4)⟩,⟨Z1235,(R (R Z5224 u87 87) u103 103),(R (R Z7738 u94 94) u111 111),Z1235⟩,⟨Z2217,(R Z5746 u103 103),Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z6720,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,(R Z4409 u124 124),(R Z7287 u111 111),Z599⟩,⟨(R u14 Z1506 14),Z5335,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u15 Z2408 15),(R Z5844 u124 124),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6843 u94 94),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4638 u124 124),(R Z7424 u94 94),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1814 u103 103),(R (R Z5469 u91 91) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2623,Z6170,Z2623,Z2623⟩,⟨Z3577,Z6950,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R Z7079 u111 111),(R u68 Z169 68)⟩,⟨Z1090,(R Z5112 u124 124),(R Z7645 u94 94),Z1090⟩,⟨Z2040,(R Z5666 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2786 117),Z6506,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4240 u87 87),Z7198,(R u65 Z421 65)⟩,⟨Z1313,(R (R Z5260 u87 87) u103 103),(R (R Z7763 u94 94) u111 111),Z1313⟩,⟨Z2259,(R Z5767 u106 106),Z2259,Z2259⟩,⟨(R u57 Z2954 57),Z6743,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4501 u124 124),(R Z7317 u111 111),(R u14 Z657 14)⟩,⟨(R u15 Z1570 15),(R Z5375 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2460 64),Z5962,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3359,Z6885,Z3359,Z3359⟩⟩,⟨⟨Z888,Z4679,(R Z7458 u111 111),Z888⟩,⟨(R u68 Z1851 68),(R Z5493 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R Z6224 u111 111),Z2665,Z2665⟩,⟨Z3637,Z6980,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,Z7007,(R u65 Z27 65)⟩,⟨Z947,(R Z4711 u124 124),Z7517,Z947⟩,⟨Z1924,(R Z5535 u103 103),Z1924,Z1924⟩,⟨(R Z2714 u124 124),Z6302,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u14 Z243 14),Z3877,(R Z7125 u111 111),(R u14 Z243 14)⟩,⟨(R Z1128 u94 94),(R Z5175 u124 124),(R Z7691 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5699 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z6602,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z512 15),(R Z4324 u91 91),(R Z7235 u111 111),(R u15 Z512 15)⟩,⟨Z1363,(R Z5294 u87 87),Z7819,Z1363⟩,⟨(R Z2342 u111 111),Z5797,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u64 Z3057 64),Z6777,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4562 u106 106),(R Z7353 u94 94),(R u14 Z678 14)⟩,⟨(R u65 Z1694 65),(R Z5419 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u111 111),Z6054,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3489,Z6911,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,Z7038,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z5064 u87 87),Z7579,(R u4 Z990 4)⟩,⟨Z1962,Z5558,Z1962,Z1962⟩,⟨(R u117 Z2738 117),Z6366,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4148 u103 103),Z7153,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1203 u32 32),(R (R Z5205 u87 87) u124 124),Z7721,(R Z1203 u32 32)⟩,⟨Z2159,(R Z5725 u103 103),Z2159,Z2159⟩,⟨(R u57 Z2918 57),Z6674,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4360 u91 91) u124 124),Z7261,(R u4 Z566 4)⟩,⟨(R Z1471 u61 61),(R Z5318 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5827,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u64 Z3221 64),(R Z6819 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4596,Z7388,(R u15 Z721 15)⟩,⟨(R Z1764 u106 106),(R Z5453 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6118,Z2585,Z2585⟩,⟨Z3543,Z6934,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3784,Z7064,(R u4 Z156 4)⟩,⟨(R u53 Z1039 53),(R Z5090 u91 91),Z7603,(R u53 Z1039 53)⟩,⟨Z1984,Z5580,Z1984,Z1984⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6442,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4196 u87 87) u91 91),Z7183,(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5229 u87 87),(R Z7744 u94 94),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),(R Z5753 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2942 121),Z6725,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4418,Z7295,(R u15 Z615 15)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5356,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2413,(R Z5851 u124 124),Z2413,Z2413⟩,⟨Z3317,Z6851,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4656,(R Z7434 u94 94),(R u1 Z814 1)⟩,⟨Z1818,(R Z5475 u91 91),Z1818,Z1818⟩,⟨Z2644,Z6186,Z2644,Z2644⟩,⟨Z3586,Z6960,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,Z7086,(R u68 Z173 68)⟩,⟨Z1099,Z5137,(R (R Z7649 u94 94) u111 111),Z1099⟩,⟨Z2056,(R Z5671 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2808 53),Z6518,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4250 u87 87),(R Z7205 u94 94),(R u65 Z428 65)⟩,⟨Z1330,(R (R Z5267 u87 87) u103 103),Z7776,Z1330⟩,⟨Z2273,(R (R Z5771 u106 106) u124 124),Z2273,Z2273⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6748,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u14 Z661 14),Z4512,(R Z7329 u111 111),(R u14 Z661 14)⟩,⟨(R u96 Z1583 96),(R Z5381 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2465,Z5982,Z2465,Z2465⟩,⟨Z3413,(R Z6891 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z897,(R Z4684 u124 124),(R Z7471 u111 111),Z897⟩,⟨(R u68 Z1859 68),(R Z5498 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z6242,Z2671,Z2671⟩,⟨Z3645,Z6986,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3675,(R Z6995 u94 94),(R u1 Z10 1)⟩,⟨Z908,Z4693,Z7479,Z908⟩,⟨Z1865,(R Z5505 u91 91),Z1865,Z1865⟩,⟨Z2681,Z6257,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),Z3858,(R Z7097 u94 94),(R u65 Z207 65)⟩,⟨Z1105,(R Z5150 u106 106),Z7667,Z1105⟩,⟨Z2072,Z5679,Z2072,Z2072⟩,⟨(R u53 Z2819 53),(R Z6546 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z453 14),Z4278,(R Z7217 u94 94),(R u14 Z453 14)⟩,⟨Z1338,(R (R (R Z5274 u87 87) u106 106) u124 124),(R Z7791 u111 111),Z1338⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5778 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3003 57),Z6760,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4536 u103 103),Z7337,(R u14 Z666 14)⟩,⟨(R u96 Z1649 96),(R Z5400 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2470 64),Z6006,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3427,(R Z6898 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7013 u111 111),(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4720,(R (R Z7528 u94 94) u111 111),(R (R Z969 u87 87) u91 91)⟩,⟨Z1945,(R Z5542 u106 106),Z1945,Z1945⟩,⟨(R u53 Z2721 53),Z6322,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3882,(R Z7132 u94 94),(R Z275 u78 78)⟩,⟨Z1150,(R Z5184 u124 124),Z7699,Z1150⟩,⟨(R u121 Z2125 121),(R (R Z5708 u103 103) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z6622,Z2898,Z2898⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4340 u91 91),Z7243,(R (R Z545 u79 79) u91 91)⟩,⟨Z1398,(R Z5302 u87 87),(R Z7830 u111 111),Z1398⟩,⟨Z2348,(R Z5804 u124 124),Z2348,Z2348⟩,⟨Z3076,Z6784,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z710 15),(R Z4569 u106 106),(R Z7360 u94 94),(R u15 Z710 15)⟩,⟨Z1729,(R Z5426 u91 91),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,Z6917,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,Z7047,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5073 u91 91),Z7586,(R u68 Z1008 68)⟩,⟨Z1968,Z5566,Z1968,Z1968⟩,⟨(R u117 Z2743 117),Z6394,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4169,(R Z7160 u111 111),(R u4 Z340 4)⟩,⟨Z1221,(R (R Z5213 u87 87) u91 91),Z7728,Z1221⟩,⟨Z2196,(R Z5734 u103 103),Z2196,Z2196⟩,⟨(R u57 Z2928 57),Z6694,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4388,(R Z7275 u111 111),(R u68 Z583 68)⟩,⟨Z1490,(R (R Z5324 u91 91) u124 124),Z1490,Z1490⟩,⟨Z2376,Z5834,Z2376,Z2376⟩,⟨(R (R Z3260 u111 111) u128 128),Z6831,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4608,(R Z7395 u111 111),(R u15 Z728 15)⟩,⟨Z1787,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1787,Z1787⟩,⟨Z2602,Z6138,Z2602,Z2602⟩,⟨Z3563,Z6940,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,Z7071,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5098 u91 91),Z7628,(R u117 Z1069 117)⟩,⟨Z2001,(R Z5657 u103 103),Z2001,Z2001⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6470,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4214 u87 87) u106 106),Z7190,(R u68 Z378 68)⟩,⟨Z1288,(R (R Z5248 u87 87) u106 106),(R Z7754 u94 94),Z1288⟩,⟨(R Z2241 u111 111),(R (R Z5758 u106 106) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6735,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4484,Z7300,(R (R Z648 u78 78) u79 79)⟩,⟨Z1553,(R Z5364 u103 103),Z1553,Z1553⟩,⟨Z2418,(R Z5861 u124 124),Z2418,Z2418⟩,⟨Z3339,Z6867,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),(R Z4664 u124 124),(R Z7445 u94 94),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z5484 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6206,Z2649,Z2649⟩,⟨Z3594,Z6967,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z6999 u94 94),(R u65 Z20 65)⟩,⟨Z915,(R Z4698 u124 124),(R Z7491 u94 94),Z915⟩,⟨(R u53 Z1885 53),Z5523,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2695,Z6276,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z214 65),Z3862,(R Z7108 u94 94),(R u65 Z214 65)⟩,⟨Z1118,(R Z5156 u106 106),Z7676,Z1118⟩,⟨(R Z2078 u103 103),Z5686,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2833 117),(R (R Z6558 u94 94) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4301 u124 124),Z7223,(R (R Z488 u78 78) u106 106)⟩,⟨Z1346,(R Z5281 u87 87),(R Z7800 u111 111),Z1346⟩,⟨(R Z2316 u61 61),(R (R Z5783 u106 106) u124 124),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3013 57),Z6768,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4542 u103 103) u124 124),(R Z7343 u94 94),(R u14 Z670 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5405 u124 124),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u64 Z2474 64),Z6022,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3458,Z6904,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,(R Z7024 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z4728 u124 124),(R Z7561 u111 111),(R u4 Z978 4)⟩,⟨Z1949,(R Z5547 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2728 53),Z6336,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3889,Z7140,(R Z280 u78 78)⟩,⟨Z1154,(R Z5191 u124 124),Z7703,Z1154⟩,⟨Z2140,(R (R (R Z5714 u103 103) u106 106) u124 124),Z2140,Z2140⟩,⟨(R Z2907 u128 128),(R Z6642 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4353 u91 91),(R Z7248 u94 94),(R u4 Z554 4)⟩,⟨(R Z1420 u32 32),(R (R Z5307 u87 87) u124 124),(R Z7840 u111 111),(R Z1420 u32 32)⟩,⟨(R u62 Z2354 62),Z5810,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u64 (R u62 Z3170 62) 64),Z6789,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4576 u106 106),(R Z7367 u111 111),(R u15 Z714 15)⟩,⟨Z1738,(R (R Z5444 u91 91) u106 106),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6088,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3533,(R Z6922 u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3764,Z7056,(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),Z5079,(R Z7592 u94 94),(R u68 Z1015 68)⟩,⟨Z1972,Z5571,Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z6414,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4178 u124 124),Z7168,(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),(R (R (R Z5219 u87 87) u91 91) u124 124),(R Z7735 u94 94),(R u96 Z1226 96)⟩,⟨Z2212,(R (R Z5740 u103 103) u124 124),Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z6716,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4398,Z7283,(R u68 Z590 68)⟩,⟨(R Z1498 u94 94),Z5331,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5840 u124 124),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6839 u94 94),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z758,Z4632,(R Z7413 u94 94),Z758⟩,⟨Z1799,(R (R Z5466 u91 91) u106 106),Z1799,Z1799⟩,⟨Z2610,Z6154,Z2610,Z2610⟩,⟨Z3572,Z6944,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,Z7076,(R u68 Z166 68)⟩,⟨Z1082,Z5109,Z7641,Z1082⟩,⟨Z2032,(R Z5663 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2782 117),(R Z6494 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4233 u87 87),Z7194,(R u1 Z389 1)⟩,⟨Z1305,(R Z5257 u87 87),(R Z7759 u94 94),Z1305⟩,⟨Z2246,(R Z5763 u106 106),Z2246,Z2246⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6739,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u14 Z654 14),Z4498,(R Z7304 u111 111),(R u14 Z654 14)⟩,⟨(R u15 Z1567 15),(R Z5372 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2454,(R Z5870 u124 124),Z2454,Z2454⟩,⟨Z3353,(R Z6875 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z873,Z4674,(R (R Z7450 u94 94) u111 111),Z873⟩,⟨(R u4 Z1837 4),(R Z5489 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6218,Z2661,Z2661⟩,⟨Z3620,Z6976,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,Z7004,(R u65 Z24 65)⟩,⟨Z938,Z4708,(R Z7512 u94 94),Z938⟩,⟨(R u117 Z1914 117),(R Z5529 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,Z6286,Z2704,Z2704⟩⟩,⟨⟨Z228,Z3874,Z7119,Z228⟩,⟨Z1125,Z5164,(R Z7685 u111 111),Z1125⟩,⟨Z2083,(R Z5695 u124 124),Z2083,Z2083⟩,⟨Z2859,Z6582,Z2859,Z2859⟩⟩,⟨⟨Z493,(R Z4314 u91 91),Z7229,Z493⟩,⟨Z1355,(R Z5288 u87 87),(R Z7809 u111 111),Z1355⟩,⟨(R Z2321 u61 61),(R Z5793 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z3037 121),Z6774,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4554 u106 106),Z7349,(R u14 Z675 14)⟩,⟨(R u1 Z1663 1),(R Z5412 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,Z6042,Z2495,Z2495⟩,⟨Z3464,Z6908,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,Z7032,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z5061 u87 87),(R Z7575 u111 111),(R u4 Z986 4)⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨(R u53 Z2735 53),Z6350,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4126,Z7148,(R u15 Z301 15)⟩,⟨Z1186,(R (R Z5198 u87 87) u106 106),Z7713,Z1186⟩,⟨Z2151,(R Z5721 u103 103),Z2151,Z2151⟩,⟨(R Z2911 u128 128),(R Z6662 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4357 u91 91) u124 124),(R (R Z7254 u94 94) u111 111),(R u4 Z561 4)⟩,⟨Z1447,(R Z5315 u91 91),(R Z7849 u111 111),Z1447⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5820 u124 124),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u64 (R u62 Z3174 62) 64),Z6800,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4586 u106 106),Z7384,(R u15 Z718 15)⟩,⟨Z1761,(R Z5449 u91 91),Z1761,Z1761⟩,⟨Z2576,Z6106,Z2576,Z2576⟩,⟨Z3539,Z6928,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,Z7060,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z5085 u124 124),Z7600,(R u53 Z1027 53)⟩,⟨Z1976,Z5576,Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z6430,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4188,(R Z7178 u94 94),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z5226 u87 87),(R Z7739 u94 94),(R u57 Z1239 57)⟩,⟨Z2223,(R (R Z5747 u103 103) u124 124),Z2223,Z2223⟩,⟨(R u121 Z2937 121),(R Z6721 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4410 u124 124),Z7288,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u62 Z1507 62),Z5336,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u15 Z2410 15),Z5846,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6844 u94 94),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4646,Z7428,(R u96 Z803 96)⟩,⟨Z1815,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1815,Z1815⟩,⟨Z2634,Z6174,Z2634,Z2634⟩,⟨Z3579,Z6953,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,Z7080,(R u68 Z170 68)⟩,⟨Z1093,Z5114,(R Z7646 u94 94),Z1093⟩,⟨Z2052,(R Z5667 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2789 117),Z6510,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4241 u87 87) u124 124),(R Z7199 u111 111),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5261 u87 87) u103 103),(R Z7764 u94 94),Z1316⟩,⟨Z2264,(R Z5768 u106 106),Z2264,Z2264⟩,⟨(R u57 Z2955 57),Z6744,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4502 u124 124),Z7320,(R u14 Z658 14)⟩,⟨Z1571,(R Z5377 u106 106),Z1571,Z1571⟩,⟨Z2461,Z5966,Z2461,Z2461⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨Z891,Z4680,Z7462,Z891⟩,⟨(R u68 Z1853 68),(R Z5494 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z6226,Z2666,Z2666⟩,⟨Z3639,(R Z6982 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,Z7009,(R u65 Z28 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4712 u124 124),Z7518,(R (R Z964 u87 87) u91 91)⟩,⟨Z1935,(R Z5537 u103 103),Z1935,Z1935⟩,⟨Z2715,Z6306,Z2715,Z2715⟩⟩,⟨⟨(R u14 Z248 14),Z3878,Z7126,(R u14 Z248 14)⟩,⟨Z1134,Z5177,(R Z7692 u94 94),Z1134⟩,⟨(R u57 Z2093 57),Z5701,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2879 64),Z6606,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z517,(R (R Z4328 u91 91) u103 103),Z7236,Z517⟩,⟨Z1364,(R (R Z5295 u87 87) u124 124),Z7821,Z1364⟩,⟨(R Z2344 u111 111),Z5798,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u64 Z3069 64),Z6780,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4563 u106 106),(R Z7356 u94 94),(R u15 Z706 15)⟩,⟨(R u65 Z1698 65),(R (R Z5420 u91 91) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6058,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3491,Z6912,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,Z7040,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z5065 u87 87),Z7582,(R u68 Z999 68)⟩,⟨Z1963,Z5559,Z1963,Z1963⟩,⟨(R u117 Z2739 117),Z6370,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4156,(R Z7155 u111 111),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1206 u32 32),(R Z5207 u87 87),Z7723,(R Z1206 u32 32)⟩,⟨Z2161,(R Z5727 u103 103),Z2161,Z2161⟩,⟨(R u57 Z2920 57),(R Z6678 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4366 u91 91),(R Z7262 u111 111),(R u68 Z574 68)⟩,⟨(R Z1472 u61 61),(R Z5319 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2365 62),Z5828,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3237 u61 61),Z6823,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u15 Z722 15),Z4600,(R Z7389 u111 111),(R u15 Z722 15)⟩,⟨Z1765,(R (R Z5455 u91 91) u103 103),Z1765,Z1765⟩,⟨Z2598,Z6122,Z2598,Z2598⟩,⟨Z3546,Z6935,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3786,(R Z7065 u111 111),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R (R Z5092 u91 91) u106 106),(R Z7620 u111 111),(R u117 Z1056 117)⟩,⟨Z1986,(R Z5581 u124 124),Z1986,Z1986⟩,⟨(R u53 Z2757 53),Z6450,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4198 u87 87),Z7184,(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z5230 u87 87),(R (R Z7745 u94 94) u111 111),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),(R Z5754 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2943 121),Z6727,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z644,Z4420,Z7296,Z644⟩,⟨(R u14 Z1517 14),Z5359,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2414 15),(R Z5854 u124 124),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,Z6852,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z819 1),Z4658,Z7436,(R u1 Z819 1)⟩,⟨(R u4 Z1822 4),(R Z5477 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z6190,Z2645,Z2645⟩,⟨Z3587,(R Z6961 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3839,Z7089,(R u68 Z174 68)⟩,⟨Z1100,(R Z5139 u103 103),(R Z7650 u94 94),Z1100⟩,⟨Z2067,Z5672,Z2067,Z2067⟩,⟨(R u53 Z2809 53),Z6526,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4252 u87 87),Z7211,(R u65 Z430 65)⟩,⟨Z1334,(R (R Z5268 u87 87) u106 106),(R Z7779 u111 111),Z1334⟩,⟨Z2275,(R Z5773 u106 106),Z2275,Z2275⟩,⟨Z2999,Z6749,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z662 14),(R Z4520 u103 103),Z7330,(R u14 Z662 14)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5387 u124 124),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u64 Z2466 64),Z5986,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3417,Z6892,Z3417,Z3417⟩⟩,⟨⟨Z899,Z4689,Z7474,Z899⟩,⟨(R u68 Z1860 68),(R Z5499 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,Z6246,Z2672,Z2672⟩,⟨Z3647,(R Z6989 u111 111),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R Z6996 u94 94),(R u1 Z14 1)⟩,⟨Z911,Z4694,(R Z7480 u111 111),Z911⟩,⟨Z1871,(R (R Z5507 u91 91) u124 124),Z1871,Z1871⟩,⟨Z2690,Z6260,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z208 65),Z3859,Z7098,(R u65 Z208 65)⟩,⟨Z1108,(R Z5151 u106 106),Z7671,Z1108⟩,⟨Z2073,Z5680,Z2073,Z2073⟩,⟨(R u53 Z2820 53),(R Z6550 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4293,Z7218,(R u14 Z459 14)⟩,⟨(R Z1339 u94 94),(R (R Z5276 u87 87) u106 106),Z7792,(R Z1339 u94 94)⟩,⟨(R Z2293 u124 124),(R Z5779 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3010 57),(R Z6761 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4538 u103 103),Z7339,(R u14 Z667 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5402,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u64 Z2471 64),Z6010,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3451,Z6899,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z7018,(R u65 Z33 65)⟩,⟨Z970,(R Z4725 u124 124),(R Z7529 u94 94),Z970⟩,⟨Z1946,(R Z5543 u106 106),Z1946,Z1946⟩,⟨(R u53 Z2722 53),Z6326,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3884,(R Z7133 u94 94),(R Z276 u78 78)⟩,⟨Z1151,Z5186,Z7700,Z1151⟩,⟨(R u121 Z2126 121),(R (R Z5709 u103 103) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,Z6630,Z2901,Z2901⟩⟩,⟨⟨Z546,(R Z4346 u91 91),Z7244,Z546⟩,⟨(R Z1415 u32 32),(R Z5303 u87 87),(R Z7834 u111 111),(R Z1415 u32 32)⟩,⟨Z2349,Z5806,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6785,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4570 u106 106),Z7364,(R u15 Z711 15)⟩,⟨Z1734,(R Z5427 u91 91),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,Z6919,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,Z7049,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z5074,(R Z7588 u94 94),(R u68 Z1010 68)⟩,⟨Z1969,Z5567,Z1969,Z1969⟩,⟨(R u117 Z2744 117),Z6402,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4172,Z7161,(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z5215 u87 87) u91 91),(R Z7730 u111 111),(R u96 Z1222 96)⟩,⟨Z2198,(R (R Z5735 u103 103) u124 124),Z2198,Z2198⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6702 u111 111),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z586 68),Z4392,Z7279,(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),(R Z5326 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5836 u124 124),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6832,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4609 u124 124),(R Z7401 u94 94),(R u15 Z729 15)⟩,⟨Z1788,(R (R Z5463 u91 91) u103 103),Z1788,Z1788⟩,⟨Z2607,Z6142,Z2607,Z2607⟩,⟨Z3566,Z6941,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R Z7072 u94 94),(R u68 Z163 68)⟩,⟨(R Z1070 u87 87),(R (R Z5099 u91 91) u124 124),(R Z7633 u94 94),(R Z1070 u87 87)⟩,⟨Z2002,(R Z5659 u103 103),Z2002,Z2002⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6474,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4220 u87 87),Z7191,(R u68 Z379 68)⟩,⟨Z1299,(R Z5249 u87 87),(R Z7755 u94 94),Z1299⟩,⟨Z2242,(R Z5760 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z6736,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4491,Z7301,(R (R Z649 u78 78) u79 79)⟩,⟨Z1564,(R Z5365 u103 103),Z1564,Z1564⟩,⟨(R u15 Z2419 15),(R Z5863 u124 124),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3341,Z6870,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4670,(R Z7447 u94 94),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R (R Z5485 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z6210,Z2658,Z2658⟩,⟨Z3595,(R Z6968 u111 111),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z7001,(R u65 Z21 65)⟩,⟨Z916,(R Z4700 u124 124),Z7501,Z916⟩,⟨(R u117 Z1903 117),Z5525,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2696,Z6278,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z218 65),Z3866,Z7112,(R u65 Z218 65)⟩,⟨Z1121,Z5157,Z7680,Z1121⟩,⟨(R Z2079 u103 103),(R Z5690 u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2834 117),(R Z6562 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4302 u124 124),(R Z7224 u111 111),(R Z490 u106 106)⟩,⟨Z1347,(R (R Z5282 u87 87) u124 124),Z7803,Z1347⟩,⟨(R Z2318 u61 61),(R Z5785 u106 106),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3014 57),(R Z6769 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4544 u103 103) u124 124),Z7345,(R u14 Z671 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5407,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2476,Z6033,Z2476,Z2476⟩,⟨Z3460,Z6905,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,Z7025,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R Z5057 u87 87),(R Z7568 u94 94),(R u4 Z980 4)⟩,⟨Z1950,(R (R Z5548 u106 106) u124 124),Z1950,Z1950⟩,⟨(R u53 Z2729 53),(R Z6338 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,Z3890,Z7141,Z281⟩,⟨Z1155,(R (R Z5193 u87 87) u91 91),Z7707,Z1155⟩,⟨Z2145,(R (R Z5716 u103 103) u106 106),Z2145,Z2145⟩,⟨Z2908,Z6646,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z555 4),(R Z4354 u91 91),(R Z7250 u94 94),(R u4 Z555 4)⟩,⟨(R u96 Z1431 96),(R Z5309 u87 87),(R Z7843 u111 111),(R u96 Z1431 96)⟩,⟨(R u14 Z2355 14),(R Z5811 u124 124),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z6790 u111 111),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4577 u106 106) u124 124),Z7368,(R u15 Z715 15)⟩,⟨Z1744,(R Z5445 u91 91),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6090 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,Z6923,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3775,Z7057,(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),Z5080,(R Z7593 u94 94),(R u68 Z1016 68)⟩,⟨Z1973,Z5572,Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z6418,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4179 u124 124),Z7173,(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),(R (R Z5221 u87 87) u91 91),(R Z7736 u94 94),(R u96 Z1228 96)⟩,⟨Z2214,(R Z5742 u103 103),Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z6717,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4406,(R Z7284 u111 111),(R u68 Z592 68)⟩,⟨Z1499,Z5332,Z1499,Z1499⟩,⟨Z2403,Z5842,Z2403,Z2403⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6840 u94 94),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4634,(R Z7420 u111 111),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1805,(R (R Z5467 u91 91) u106 106),Z1805,Z1805⟩,⟨Z2611,(R Z6158 u111 111),Z2611,Z2611⟩,⟨Z3574,Z6947,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,Z7077,(R u68 Z167 68)⟩,⟨Z1087,Z5110,(R Z7643 u94 94),Z1087⟩,⟨Z2033,(R Z5664 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2783 117),Z6498,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4236 u87 87),Z7196,(R u65 Z415 65)⟩,⟨Z1310,(R (R (R Z5258 u87 87) u103 103) u106 106),(R (R Z7760 u94 94) u111 111),Z1310⟩,⟨Z2248,(R Z5764 u106 106),Z2248,Z2248⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6740,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u14 Z655 14),Z4499,Z7305,(R u14 Z655 14)⟩,⟨Z1568,(R Z5373 u106 106),Z1568,Z1568⟩,⟨(R u64 Z2457 64),Z5954,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3355,(R Z6878 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z882,Z4676,(R Z7451 u94 94),Z882⟩,⟨(R u4 Z1838 4),(R Z5490 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,Z6220,Z2662,Z2662⟩,⟨Z3632,Z6978,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,Z7005,(R u65 Z25 65)⟩,⟨Z941,(R Z4709 u124 124),Z7513,Z941⟩,⟨(R u117 Z1917 117),Z5531,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z6294,Z2705,Z2705⟩⟩,⟨⟨(R u14 Z237 14),Z3875,Z7122,(R u14 Z237 14)⟩,⟨(R Z1126 u94 94),(R Z5169 u124 124),(R Z7688 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z5697,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2876 64),(R Z6592 u111 111),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4316 u91 91),Z7232,(R u15 Z500 15)⟩,⟨Z1358,(R (R Z5289 u87 87) u124 124),(R Z7812 u111 111),Z1358⟩,⟨Z2328,Z5795,Z2328,Z2328⟩,⟨(R u121 Z3039 121),Z6775,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4556 u106 106),(R Z7350 u111 111),(R u14 Z676 14)⟩,⟨(R u65 Z1689 65),Z5414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z6046,Z2498,Z2498⟩,⟨Z3465,Z6909,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R Z7034 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5062 u87 87) u103 103),Z7576,(R u4 Z987 4)⟩,⟨Z1959,Z5555,Z1959,Z1959⟩,⟨(R (R u53 Z2736 53) u61 61),Z6358,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4143,(R Z7149 u111 111),(R (R Z328 u79 79) u87 87)⟩,⟨Z1189,(R Z5201 u87 87),(R Z7715 u111 111),Z1189⟩,⟨Z2154,(R (R Z5722 u103 103) u124 124),Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z6666,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4358 u91 91) u124 124),Z7259,(R u4 Z563 4)⟩,⟨(R Z1469 u61 61),(R (R Z5316 u91 91) u103 103),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2360 62),Z5822,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6803 u111 111),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4588 u106 106),(R Z7385 u111 111),(R u15 Z719 15)⟩,⟨(R Z1762 u106 106),(R Z5450 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6110,Z2581,Z2581⟩,⟨Z3540,(R Z6929 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,Z7062,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z5087,Z7601,(R u53 Z1032 53)⟩,⟨Z1978,Z5577,Z1978,Z1978⟩,⟨Z2753,Z6434,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R Z4190 u87 87),Z7179,(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z5227 u87 87),(R Z7742 u94 94),(R u57 Z1242 57)⟩,⟨Z2224,(R Z5749 u103 103),Z2224,Z2224⟩,⟨(R u121 Z2938 121),Z6722,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4411 u124 124),(R Z7290 u111 111),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u14 Z1508 14),(R Z5337 u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2411 15),(R Z5847 u124 124),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6845 u94 94) u111 111),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4648,(R Z7431 u111 111),(R u96 Z804 96)⟩,⟨(R Z1816 u103 103),(R (R Z5472 u91 91) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2635,Z6178,Z2635,Z2635⟩,⟨Z3583,(R Z6956 u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,Z7083,(R u68 Z171 68)⟩,⟨Z1097,Z5130,(R Z7647 u94 94),Z1097⟩,⟨Z2053,(R Z5668 u106 106),Z2053,Z2053⟩,⟨Z2806,Z6514,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4242 u87 87) u124 124),Z7200,(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5264 u87 87) u103 103),(R (R Z7766 u94 94) u111 111),Z1328⟩,⟨Z2266,(R Z5769 u106 106),Z2266,Z2266⟩,⟨(R u57 Z2956 57),(R Z6745 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4504 u124 124),Z7321,(R u14 Z659 14)⟩,⟨(R u15 Z1572 15),(R Z5378 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2462 64),Z5970,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩,⟨⟨Z894,(R Z4681 u124 124),Z7463,Z894⟩,⟨(R u68 Z1854 68),(R Z5495 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6234,Z2667,Z2667⟩,⟨Z3641,Z6983,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,Z7010,(R u65 Z29 65)⟩,⟨(R Z966 u87 87),Z4717,(R Z7522 u94 94),(R Z966 u87 87)⟩,⟨Z1937,(R Z5538 u103 103),Z1937,Z1937⟩,⟨(R Z2716 u124 124),(R Z6310 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z251,Z3879,(R Z7128 u94 94),Z251⟩,⟨Z1135,Z5179,(R Z7693 u94 94),Z1135⟩,⟨(R u57 Z2095 57),(R Z5702 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,Z6610,Z2892,Z2892⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4330 u91 91) u106 106),(R Z7238 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨Z1366,(R Z5297 u87 87),(R Z7824 u111 111),Z1366⟩,⟨(R Z2345 u111 111),Z5801,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u64 Z3070 64),Z6781,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4564 u106 106),(R Z7357 u94 94),(R u15 Z707 15)⟩,⟨(R u65 Z1700 65),(R Z5422 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6062 u94 94),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3493,Z6913,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,Z7042,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5069 u87 87),Z7583,(R u68 Z1002 68)⟩,⟨Z1964,Z5562,Z1964,Z1964⟩,⟨(R u117 Z2740 117),Z6374,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z4160,Z7156,Z334⟩,⟨(R Z1207 u32 32),(R (R Z5208 u87 87) u91 91),(R Z7724 u111 111),(R Z1207 u32 32)⟩,⟨Z2162,(R Z5728 u103 103),Z2162,Z2162⟩,⟨(R u57 Z2921 57),Z6682,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4367 u91 91),Z7263,(R u68 Z577 68)⟩,⟨(R Z1473 u61 61),(R Z5320 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u14 Z2366 14),(R Z5829 u124 124),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3255,(R Z6826 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z723 15),Z4601,Z7390,(R u15 Z723 15)⟩,⟨Z1773,(R (R Z5457 u91 91) u103 103),Z1773,Z1773⟩,⟨Z2599,Z6126,Z2599,Z2599⟩,⟨Z3547,(R Z6936 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,Z7066,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z5094 u91 91),Z7621,(R u117 Z1058 117)⟩,⟨Z1990,Z5583,Z1990,Z1990⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6454 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4200 u87 87),(R Z7185 u111 111),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z5231 u87 87),(R Z7749 u94 94),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),(R Z5755 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2944 121),(R Z6728 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,(R Z4472 u103 103),(R Z7297 u94 94),Z645⟩,⟨(R u62 Z1518 62),(R Z5360 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2415,Z5856,Z2415,Z2415⟩,⟨Z3333,(R Z6853 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z825 1),(R Z4661 u124 124),Z7438,(R u1 Z825 1)⟩,⟨(R u4 Z1825 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R Z6194 u94 94),Z2646,Z2646⟩,⟨Z3589,Z6962,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3840,Z7091,(R u1 Z176 1)⟩,⟨Z1101,(R (R Z5145 u103 103) u124 124),Z7656,Z1101⟩,⟨Z2068,Z5675,Z2068,Z2068⟩,⟨(R u53 Z2810 53),(R Z6534 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4254 u91 91),(R Z7212 u111 111),(R u65 Z431 65)⟩,⟨(R Z1335 u94 94),(R (R Z5269 u87 87) u106 106),(R Z7784 u111 111),(R Z1335 u94 94)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5774 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),(R Z6754 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4524 u103 103),Z7332,(R u14 Z663 14)⟩,⟨(R u96 Z1637 96),Z5389,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2467,(R Z5989 u94 94),Z2467,Z2467⟩,⟨Z3420,Z6893,Z3420,Z3420⟩⟩,⟨⟨Z901,Z4690,Z7475,Z901⟩,⟨(R u68 Z1862 68),(R (R Z5500 u91 91) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,Z6250,Z2673,Z2673⟩,⟨Z3649,(R Z6992 u94 94),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3682,(R Z6997 u94 94),(R u1 Z17 1)⟩,⟨Z913,Z4696,(R Z7483 u111 111),Z913⟩,⟨(R u53 Z1874 53),(R Z5521 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2691,Z6262,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z212 65),Z3860,Z7101,(R u65 Z212 65)⟩,⟨Z1114,(R Z5153 u106 106),Z7674,Z1114⟩,⟨Z2076,Z5683,Z2076,Z2076⟩,⟨(R u53 Z2821 53),(R Z6553 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,Z4298,Z7221,Z464⟩,⟨(R Z1340 u94 94),(R Z5277 u87 87),(R Z7794 u111 111),(R Z1340 u94 94)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5780 u106 106) u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),Z6764,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4540 u103 103),(R Z7340 u111 111),(R u14 Z668 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5403,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2472,Z6014,Z2472,Z2472⟩,⟨Z3452,Z6901,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7019 u111 111),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4726 u124 124),(R Z7536 u111 111),(R u4 Z973 4)⟩,⟨Z1947,(R Z5544 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2724 53),Z6330,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z277,Z3885,(R (R Z7134 u94 94) u111 111),Z277⟩,⟨Z1152,(R Z5187 u124 124),Z7701,Z1152⟩,⟨(R u121 Z2128 121),(R (R Z5710 u103 103) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,Z6634,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),(R Z4349 u91 91),(R Z7245 u111 111),(R u4 Z548 4)⟩,⟨Z1418,(R (R Z5304 u87 87) u124 124),(R Z7837 u111 111),Z1418⟩,⟨(R u62 Z2351 62),Z5807,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6787,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4572 u106 106),Z7365,(R u15 Z712 15)⟩,⟨Z1735,(R (R Z5428 u91 91) u124 124),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6082,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,Z6920,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R Z7050 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5077 u103 103),(R Z7589 u94 94),(R u68 Z1012 68)⟩,⟨Z1970,Z5568,Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z6406,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4175,(R Z7164 u111 111),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),(R (R Z5216 u87 87) u91 91),(R Z7733 u94 94),(R u96 Z1223 96)⟩,⟨Z2207,(R Z5737 u103 103),Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z6713,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4394,(R Z7280 u111 111),(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),(R Z5329 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2398 u78 78) u126 126),Z5838,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R Z3263 u111 111),(R Z6836 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4612 u124 124),Z7405,(R u15 Z730 15)⟩,⟨Z1789,(R (R Z5464 u91 91) u106 106),Z1789,Z1789⟩,⟨Z2608,Z6150,Z2608,Z2608⟩,⟨Z3568,Z6942,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,Z7073,(R u68 Z164 68)⟩,⟨Z1076,(R Z5101 u91 91),Z7637,Z1076⟩,⟨Z2003,(R (R Z5660 u103 103) u124 124),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6478,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z384,(R Z4224 u87 87),(R Z7192 u94 94),Z384⟩,⟨Z1300,(R Z5254 u87 87),(R (R Z7756 u94 94) u111 111),Z1300⟩,⟨Z2243,(R Z5761 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2949 57),Z6737,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4493,Z7302,(R Z651 u79 79)⟩,⟨(R u15 Z1565 15),(R Z5366 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2420 15),Z5865,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3351,(R Z6871 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z859,Z4672,(R Z7448 u94 94),Z859⟩,⟨(R u4 Z1834 4),(R Z5487 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,Z6214,Z2659,Z2659⟩,⟨Z3596,(R Z6972 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,Z7002,(R u65 Z22 65)⟩,⟨Z917,Z4705,(R Z7502 u94 94),Z917⟩,⟨(R u117 Z1905 117),Z5527,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2698,Z6280,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z219 65),Z3868,Z7116,(R u65 Z219 65)⟩,⟨(R Z1123 u94 94),Z5161,(R Z7682 u111 111),(R Z1123 u94 94)⟩,⟨(R Z2080 u103 103),Z5692,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2843 117),Z6570,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4304 u124 124),Z7225,(R (R Z491 u78 78) u106 106)⟩,⟨Z1349,(R Z5284 u87 87),(R Z7805 u111 111),Z1349⟩,⟨(R Z2319 u61 61),(R (R Z5787 u106 106) u124 124),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z3015 57),Z6770,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4550 u103 103),Z7347,(R u14 Z672 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5409 u124 124),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2491,Z6034,Z2491,Z2491⟩,⟨Z3462,Z6906,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3724,(R Z7028 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5058 u87 87) u91 91),Z7572,(R u4 Z982 4)⟩,⟨Z1952,(R Z5550 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2731 53),(R Z6340 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3892,(R Z7142 u111 111),(R u15 Z289 15)⟩,⟨Z1182,(R Z5194 u87 87),Z7708,Z1182⟩,⟨Z2147,(R Z5717 u103 103),Z2147,Z2147⟩,⟨(R Z2909 u128 128),Z6654,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4355 u91 91),(R Z7252 u94 94),(R u4 Z557 4)⟩,⟨(R u96 Z1432 96),(R (R Z5311 u87 87) u124 124),Z7844,(R u96 Z1432 96)⟩,⟨(R u62 Z2356 62),Z5813,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u64 (R u62 Z3172 62) 64),Z6791,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4578 u106 106) u124 124),(R Z7380 u111 111),(R u15 Z716 15)⟩,⟨Z1750,(R Z5447 u91 91),Z1750,Z1750⟩,⟨Z2560,Z6094,Z2560,Z2560⟩,⟨Z3536,Z6926,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3776,(R Z7058 u94 94),(R u4 Z151 4)⟩,⟨Z1018,Z5081,(R (R Z7594 u94 94) u111 111),Z1018⟩,⟨Z1974,Z5573,Z1974,Z1974⟩,⟨(R u117 Z2750 117),Z6422,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4180 u124 124),Z7176,(R u4 Z352 4)⟩,⟨(R Z1231 u87 87),(R Z5223 u87 87),(R Z7737 u94 94),(R Z1231 u87 87)⟩,⟨Z2215,(R (R Z5744 u103 103) u124 124),Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4408,Z7285,Z595⟩,⟨Z1505,Z5333,Z1505,Z1505⟩,⟨(R u15 Z2405 15),Z5843,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3269 64),(R Z6842 u94 94),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4637 u124 124),Z7421,(R u15 (R u14 Z760 14) 15)⟩,⟨(R Z1813 u103 103),(R (R Z5468 u91 91) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2613,Z6162,Z2613,Z2613⟩,⟨Z3575,(R Z6949 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,Z7078,(R u68 Z168 68)⟩,⟨Z1088,Z5111,(R Z7644 u94 94),Z1088⟩,⟨Z2036,(R Z5665 u106 106),Z2036,Z2036⟩,⟨(R u117 Z2785 117),Z6502,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4238 u87 87),Z7197,(R u65 Z418 65)⟩,⟨Z1311,(R (R Z5259 u87 87) u103 103),(R Z7761 u94 94),Z1311⟩,⟨Z2254,(R (R Z5765 u106 106) u124 124),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6742,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u14 Z656 14),Z4500,(R Z7310 u94 94),(R u14 Z656 14)⟩,⟨(R u15 Z1569 15),(R Z5374 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2459,Z5958,Z2459,Z2459⟩,⟨Z3357,Z6884,Z3357,Z3357⟩⟩,⟨⟨Z885,Z4678,Z7457,Z885⟩,⟨(R u68 Z1848 68),(R (R Z5491 u91 91) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,(R Z6222 u111 111),Z2663,Z2663⟩,⟨Z3633,(R Z6979 u111 111),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7006 u111 111),(R u65 Z26 65)⟩,⟨Z942,(R Z4710 u124 124),Z7516,Z942⟩,⟨(R Z1919 u103 103),(R Z5533 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2713 u124 124),Z6298,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u14 Z242 14),Z3876,Z7124,(R u14 Z242 14)⟩,⟨(R Z1127 u94 94),Z5171,(R Z7689 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z5698,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2877 64),Z6594,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4322 u91 91),Z7234,(R u15 Z506 15)⟩,⟨Z1361,(R Z5291 u87 87),Z7813,Z1361⟩,⟨Z2330,Z5796,Z2330,Z2330⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6776 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4561 u106 106),Z7351,(R u14 Z677 14)⟩,⟨(R u65 Z1692 65),(R Z5416 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6050,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3467,Z6910,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,Z7037,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5063 u87 87) u106 106),(R Z7578 u94 94),(R u4 Z989 4)⟩,⟨Z1961,(R Z5556 u124 124),Z1961,Z1961⟩,⟨(R u117 Z2737 117),(R Z6362 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4144,Z7152,(R (R Z329 u79 79) u103 103)⟩,⟨Z1192,(R Z5204 u87 87),(R Z7720 u111 111),Z1192⟩,⟨Z2157,(R Z5724 u103 103),Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z6673,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4359 u91 91) u124 124),Z7260,(R u4 Z564 4)⟩,⟨(R Z1470 u61 61),(R (R Z5317 u91 91) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2362 62),(R Z5825 u124 124),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3211,(R Z6808 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z720 15),Z4592,Z7386,(R u15 Z720 15)⟩,⟨(R Z1763 u106 106),(R (R Z5451 u91 91) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6114,Z2582,Z2582⟩,⟨Z3542,Z6930,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3783,Z7063,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R Z5088 u91 91),(R Z7602 u111 111),(R u53 Z1038 53)⟩,⟨Z1982,(R Z5578 u124 124),Z1982,Z1982⟩,⟨(R u53 Z2754 53),Z6441,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4194 u87 87) u91 91),Z7182,(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R Z5228 u87 87),(R Z7743 u94 94),(R u57 Z1248 57)⟩,⟨Z2225,(R (R Z5751 u103 103) u124 124),Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6724,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4412 u124 124),Z7293,(R u14 Z609 14)⟩,⟨(R u62 Z1509 62),Z5339,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2412,Z5849,Z2412,Z2412⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z6846 u94 94),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4653,Z7432,(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1817 u103 103),(R Z5474 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2639,Z6182,Z2639,Z2639⟩,⟨Z3585,Z6957,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R Z7085 u94 94),(R u68 Z172 68)⟩,⟨Z1098,(R Z5135 u124 124),(R Z7648 u94 94),Z1098⟩,⟨Z2055,(R (R Z5669 u106 106) u124 124),Z2055,Z2055⟩,⟨(R u53 Z2807 53),Z6517,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4244 u87 87) u124 124),Z7204,(R u65 Z427 65)⟩,⟨Z1329,(R (R (R Z5265 u87 87) u103 103) u124 124),(R Z7773 u111 111),Z1329⟩,⟨Z2267,(R Z5770 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2981 121),Z6746,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4510,Z7323,(R u14 Z660 14)⟩,⟨(R u15 Z1573 15),(R (R Z5379 u106 106) u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u64 Z2464 64),Z5978,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨Z895,(R Z4682 u124 124),(R Z7465 u111 111),Z895⟩,⟨(R u68 Z1857 68),(R (R Z5496 u91 91) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6236,Z2668,Z2668⟩,⟨Z3642,Z6985,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,Z7011,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),Z4718,(R Z7525 u94 94),(R Z967 u91 91)⟩,⟨Z1939,(R (R Z5539 u103 103) u124 124),Z1939,Z1939⟩,⟨(R Z2717 u124 124),Z6316,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z264,Z3880,(R Z7129 u94 94),Z264⟩,⟨Z1137,(R Z5180 u124 124),(R (R Z7694 u94 94) u111 111),Z1137⟩,⟨(R u121 Z2121 121),Z5704,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2895,Z6614,Z2895,Z2895⟩⟩,⟨⟨(R Z543 u91 91),(R Z4334 u91 91),Z7239,(R Z543 u91 91)⟩,⟨Z1367,(R Z5299 u87 87),(R Z7827 u111 111),Z1367⟩,⟨Z2346,Z5802,Z2346,Z2346⟩,⟨(R u64 Z3071 64),Z6782,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4566 u106 106),(R Z7358 u94 94),(R u15 Z708 15)⟩,⟨Z1706,(R Z5424 u91 91),Z1706,Z1706⟩,⟨(R (R Z2505 u111 111) u128 128),Z6069,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3495,(R Z6914 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,(R Z7043 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5070 u87 87) u124 124),Z7584,(R u68 Z1004 68)⟩,⟨Z1965,(R Z5563 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z6382,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4166,Z7158,(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z5211 u87 87) u91 91) u103 103),Z7725,(R Z1208 u32 32)⟩,⟨Z2189,(R (R Z5729 u103 103) u124 124),Z2189,Z2189⟩,⟨(R u57 Z2926 57),(R Z6690 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4368 u91 91),Z7268,(R u68 Z580 68)⟩,⟨Z1485,(R Z5322 u91 91),Z1485,Z1485⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5831,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6827,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4604,(R Z7392 u111 111),(R u15 Z724 15)⟩,⟨Z1776,(R (R Z5458 u91 91) u103 103),Z1776,Z1776⟩,⟨Z2600,(R Z6130 u94 94),Z2600,Z2600⟩,⟨Z3548,Z6937,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,Z7069,(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z5095 u91 91),Z7625,(R u117 Z1059 117)⟩,⟨Z1995,(R Z5585 u124 124),Z1995,Z1995⟩,⟨(R u53 Z2759 53),(R Z6456 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4208 u87 87),Z7186,(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5232 u87 87) u124 124),(R Z7750 u94 94),(R u121 Z1279 121)⟩,⟨Z2239,(R Z5756 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2945 121),Z6732,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4476 u106 106),Z7298,(R (R Z646 u78 78) u79 79)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z5362,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R u15 Z2416 15),(R Z5857 u124 124),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3335,Z6858,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z840 65),(R Z4662 u124 124),(R Z7441 u111 111),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R Z5480 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z6198,Z2647,Z2647⟩,⟨Z3591,Z6964,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3841,Z7093,(R u65 Z202 65)⟩,⟨Z1102,(R Z5147 u103 103),(R Z7657 u111 111),Z1102⟩,⟨Z2070,Z5676,Z2070,Z2070⟩,⟨(R u53 Z2817 53),(R Z6538 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,Z4258,Z7215,Z436⟩,⟨(R Z1336 u94 94),(R (R Z5270 u87 87) u106 106),(R Z7788 u111 111),(R Z1336 u94 94)⟩,⟨(R Z2290 u106 106),(R Z5775 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),Z6755,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4528 u103 103),(R Z7333 u94 94),(R u14 Z664 14)⟩,⟨(R u96 Z1638 96),(R Z5394 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2468 64),(R Z5990 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨Z903,Z4691,(R Z7476 u111 111),Z903⟩,⟨(R u68 Z1863 68),(R Z5502 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6252,Z2677,Z2677⟩,⟨Z3671,(R Z6993 u94 94),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36500 ok36500)
