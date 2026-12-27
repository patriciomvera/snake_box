import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34252 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 7969876226739257507860) (lf 90117)) (node (lf 1400971) (lf 1144037459715145824) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132620) (lf 9298167918430513791028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133264657432618) (lf 1022405086275698708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 3416479) (lf 14899429402) (lf 10403029131)) (node (lf 16174686353) (lf 14362001462) (lf 16174686353) (lf 16174686353)) (node (lf 6107586579) (lf 1135039055815114806) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074449) (lf 1022424878559035428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980840614172431630340) (lf 837765197128482862) (lf 118759067680816) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 16912449626) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 9372026965513663807564) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543862660726840) (lf 1022435876628267088) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813465) (lf 1144016568389681157) (lf 14899937368) (lf 15100813465)) (node (lf 127008023060679) (lf 963865983809404974) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 1135030259721961562) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 8560027918612425900046) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3490139) (lf 90170020102166) (lf 1204363)) (node (lf 129754184630412) (lf 1117019160485757030) (lf 129754184630412) (lf 129754184630412)) (node (lf 122609573945487) (lf 963872580610506806) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 16845537300) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 139647037456389) (lf 7674593222366639472676) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 126456320278586) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 8855364999165921312826) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 1022435873809694758) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 1144009971790233646) (lf 120959030247484) (lf 1677910037)) (node (lf 8389107765) (lf 139653412798566) (lf 8389107765) (lf 8389107765)) (node (lf 140202699579599) (lf 9372026966613175435342) (lf 140202699579599) (lf 140202699579599)) (node (lf 1007675) (lf 127558584352872) (lf 1007675) (lf 1007675))) (node (node (lf 12148056227) (lf 1008919575154917454) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 9150620984139798331438) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 9371972933313251541088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309863) (lf 107761669537806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3424615) (lf 990900779739562006) (lf 188423)) (node (lf 97318524510351) (lf 11677384750) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434513) (lf 1135020364117164086) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941709) (lf 16845553686) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 13825531982) (lf 127554355527716) (lf 3288604689)) (node (lf 1098979476296204436) (lf 13825114190) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976533143) (lf 1026922976333479994) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 16845766704) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1116991671687872519) (lf 118760007204926) (lf 14563877013)) (node (lf 12752191664) (lf 963865983540707374) (lf 12752191664) (lf 12752191664)) (node (lf 123710025212065) (lf 1080987063388209236) (lf 123710025212065) (lf 123710025212065)) (node (lf 14093884496544902529086) (lf 84671790792716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486285992611741450374) (lf 125351037140999) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 837768492777685044) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 9372081023002843512934) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277113) (lf 7674539170375017906196) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3391859) (lf 990893083426488346) (lf 1384583)) (node (lf 8781505959233624260750) (lf 112162266251316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 126450683035702) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 1022413883174158368) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 16107217008) (lf 104464745218086) (lf 1812127763)) (node (lf 66524279136281) (lf 16643981396) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769369) (lf 9372080998813587701818) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800631) (lf 127558583386172) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813709) (lf 138547391594550) (lf 118760544075846) (lf 2214813709)) (node (lf 97926090784102505085681668) (lf 918829987132964910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 1117010363385856086) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 118756651761676) (lf 3211529) (lf 3211529))) (node (node (lf 11879653543) (lf 1117010363385823237) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1026919677798547508) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 124809334849548) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211591) (lf 747678906030800916) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 114359142055956) (lf 286731)) (node (lf 12550758563) (lf 1080989263955099748) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139655) (lf 9150611980239078457396) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941707) (lf 1022418280415428628) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 3539325) (lf 96767761055776) (lf 11476787339)) (node (lf 3691421747) (lf 15435874358) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 1144052852273938486) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057660081) (lf 124809335046180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 810731505810817156) (lf 95663149137925) (lf 855785088431390776) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 131956428636256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1558312547386998810) (lf 113255738146894) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 136905641238745) (lf 15235416144) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2617548835) (lf 112159112200268) (lf 15571075176) (lf 2617548835)) (node (lf 127008023109831) (lf 1026916379263713326) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1117018059967332442) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375389) (lf 990883187016384526) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3408225) (lf 91269531746326) (lf 1597587)) (node (lf 26941189349415) (lf 1144040758250029158) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439662223) (lf 1116994970222805046) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 1022408384944848918) (lf 8389501029) (lf 8389501029))) (node (node (lf 927820697673220230) (lf 12080021509) (lf 8560081973902582349860) (lf 927820697673220230)) (node (lf 11363464596172608782356) (lf 139650460008506) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12618104419007622332438) (lf 102260621869114) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 1044959919260631078) (lf 2056437) (lf 2056437))) (node (node (lf 2214797333) (lf 918833288956182580) (lf 1044942872669356092) (lf 2214797333)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (node (lf 139653010940110) (lf 1026938369496236116) (lf 139653010940110) (lf 139653010940110)) (node (lf 2072701) (lf 5682263784414951669772) (lf 2072701) (lf 2072701))) (node (node (lf 15369412773) (lf 1080977169192976462) (lf 15369412773) (lf 15369412773)) (node (lf 7047159881) (lf 9372062977818008420398) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 9372081019704308629600) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 122060555796494) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3359083) (lf 14765178902) (lf 1237127)) (node (lf 105015240155279) (lf 11677630510) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901283135817486237712) (lf 136347495596086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 124804905009178) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 14362386518) (lf 96768163708966) (lf 10805715087)) (node (lf 34638441930775) (lf 125358150811726) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 1144016568389943354) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 1022435875017654328) (lf 16712114357) (lf 16712114357))) (node (node (lf 7969822190145161576596) (lf 1144013269854748679) (lf 990900782826569796) (lf 7969822190145161576596)) (node (lf 12349472928) (lf 1116988373153005614) (lf 12349472928) (lf 12349472928)) (node (lf 123709890961617) (lf 1144039658134208596) (lf 123709890961617) (lf 123709890961617)) (node (lf 140203773386943) (lf 738667308729532428) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1384489) (lf 136348368306260) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 9150422829054728552500) (lf 13893214411) (lf 13893214411)) (node (lf 136904835916005) (lf 1022398488668962828) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440955) (lf 84672327663636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3252619) (lf 120956614311962) (lf 1384581)) (node (lf 1369121227842846736) (lf 12080332852) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 132506252353681) (lf 1035951066443415606) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 1022424878290599968) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 16644104312) (lf 118758396592166) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 123159664394326) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297449857048) (lf 1008918473160163404) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114800375) (lf 124809335259198) (lf 17114800375) (lf 17114800375))) (node (node (lf 4093861901) (lf 139646432886791) (lf 14899789894) (lf 4093861901)) (node (lf 918844288368394372) (lf 7896134300734210031662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 8486529212276024311894) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 127552744914956) (lf 3326217) (lf 3326217))) (node (node (lf 12416524453) (lf 1144031961552699399) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 8412679166894570913844) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 1022398488803180558) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375437) (lf 828743699323617300) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1044956069761974292) (lf 1138821)) (node (lf 11476967565) (lf 1135032459349426276) (lf 11476967565) (lf 11476967565)) (node (lf 12322920481182758551566) (lf 9298194940028278063156) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958091) (lf 1022425976996937748) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 3441023) (lf 10737909792) (lf 1155085)) (node (lf 12550840499) (lf 17046683702) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 8265060181606887161914) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8892402629997261095088) (lf 1022413883576811558) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777027746147745798) (lf 95666437832750) (lf 104465953177656) (lf 10256777027746147745798)) (node (lf 1126004372998078634) (lf 126459138850916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15034196172) (lf 1035941170838716494) (lf 15034196172) (lf 15034196172)) (node (lf 1121531563521933496) (lf 14496325720) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11208532131) (lf 1035940073407561804) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 1144009971320176686) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 1135033558256894042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 96766553096206) (lf 3277089) (lf 3277089)))) (node (node (node (lf 172037) (lf 3514795) (lf 990893083158052886) (lf 172037)) (node (lf 26941189316623) (lf 1144046255204073479) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 1117004865827602486) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 1022425977131155478) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 1089590) (lf 101166076067876) (lf 1187857)) (node (lf 101716973625493) (lf 13690945612) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1135009369000935482) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 124806381404208) (lf 2056439) (lf 2056439))) (node (node (lf 5972959257) (lf 98962086723589) (lf 13959299132) (lf 5972959257)) (node (lf 17114325167) (lf 6862999539014284247086) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 1135024762163740756) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436586065690684) (lf 7231790286609372577804) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 56628540153895) (lf 1144027563506122759) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012103) (lf 963869282075590708) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 9372026978707803340900) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 127552879132686) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598021) (lf 3539307) (lf 720660606801412122) (lf 598021)) (node (lf 105015105904783) (lf 125356003328046) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178595533) (lf 1008923970718318646) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927727) (lf 120956614631450) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 1089626) (lf 8560118003799113007142) (lf 11879456909)) (node (lf 30239992635415) (lf 138552290541646) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 8855464078357723643962) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982748852) (lf 15235219512) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 50031738707979) (lf 5637586949) (lf 114362363281476) (lf 50031738707979)) (node (lf 13624713411) (lf 837765193840148526) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764496) (lf 1117024657037197396) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555359906676926) (lf 101164465455116) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7046766631) (lf 117653784674309) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 8412634130898297126964) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 1022407284762116108) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 7674566191972782178324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3449251) (lf 999903581216161818) (lf 1646737)) (node (lf 16174686383) (lf 131953475846196) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966672) (lf 1035953265466703926) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 124809335013408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 16912539772) (lf 127554489745446) (lf 12013723795)) (node (lf 16711622837) (lf 136353804124246) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 8486466156383682871372) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 15235317828) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093812749) (lf 963872583764852794) (lf 122060556337232) (lf 4093812749)) (node (lf 1026932878649892996) (lf 9150512897748741242926) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 9371981935014948159574) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 81373390077966) (lf 3260687) (lf 3260687))) (node (node (lf 15637881001) (lf 131950321729626) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 9371909858729212428340) (lf 130306155323533) (lf 130306155323533)) (node (lf 893003) (lf 936826794463068174) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 855765297222090772) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 6789122477532624715798) (lf 1138823)) (node (lf 15906152589) (lf 1144039658738401380) (lf 15906152589) (lf 15906152589)) (node (lf 122609573945543) (lf 9372026952319524274228) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 124809334915092) (lf 2056395) (lf 2056395))) (node (node (lf 13758505101) (lf 1105925) (lf 122060555943968) (lf 13758505101)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 9371864826031473524794) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 974947) (lf 1022424878693253158) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 1116988374025961518) (lf 122060556140600) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 139653278580836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295948) (lf 9298167932724164952142) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 127558584336488) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013854883) (lf 1135019265209892940) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 8855464071760653877294) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 1144046255204073562) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 9529950222) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3457381) (lf 10066821142) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 1144052852743716988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 113255738097718) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 138003608682518) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 12483354682) (lf 8560172045895129923620) (lf 5435957263)) (node (lf 1098979476296319140) (lf 131955086458956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 8855401027962940342330) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 1022435874480783408) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1035926879268028468) (lf 1802300) (lf 12416393367)) (node (lf 12819308705) (lf 9297969756748374245422) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401054597152) (lf 131948912263252) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 139105000063196) (lf 6789095450437302304780) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88859811084653856798556166) (lf 8926216276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1135006070465806388) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 9298240003512342544486) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 82473304375316) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3441009) (lf 87971265249306) (lf 598057)) (node (lf 8781505959783715651750) (lf 138550143057966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573265) (lf 1135024762163740726) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 15234973722) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 15301927012) (lf 122056931246118) (lf 14027202705)) (node (lf 1515577) (lf 15033172052) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 9298239979323086733370) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 124808529051708) (lf 8121147479) (lf 8121147479))) (node (node (lf 12483518602) (lf 126452763508790) (lf 14899773508) (lf 12483518602)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1144052852273938516) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3416479) (lf 104463000387596) (lf 3416479) (lf 3416479))) (node (node (lf 3825606697) (lf 1026938371845161046) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 927840485325258804) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 1022421578413490188) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 7231862348601457147924) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 118757591285786) (lf 7379454317793767374980)) (node (lf 1450153) (lf 12482723894) (lf 1450153) (lf 1450153)) (node (lf 5839167571) (lf 1117019159478976566) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 16845635616) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 990896383437815856) (lf 7748434236364146507923)) (node (lf 1116994424494424216) (lf 15301640282) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117015867454570696) (lf 8412724216084984234060) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 124809469542470) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1318945) (lf 1080966172666970117) (lf 127557308317776) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1008901980485746734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 9372062999808240975958) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 84671925010446) (lf 3277077) (lf 3277077))) (node (node (lf 3959775243) (lf 139646433181703) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629901) (lf 1080962874132348980) (lf 130306960629901) (lf 130306960629901)) (node (lf 909355) (lf 15234875406) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 9932603412) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 8560172037099036901396) (lf 155653)) (node (lf 11745452195) (lf 1035953267547095140) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 9371954894725486215220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 1022407285298987028) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 3441021) (lf 127553684439066) (lf 11476770955)) (node (lf 16174686377) (lf 737334) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 1144046255204073526) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 1022425978070679588) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516071190675) (lf 918829990421299246) (lf 14765391920) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 17046683738) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454455960) (lf 9298276018015710412876) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1693419987324829752) (lf 124809335406672) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 15100813457) (lf 1144016568860000314) (lf 127557845188696) (lf 15100813457)) (node (lf 118211393151171) (lf 8855401021365870575662) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 1144037459110920282) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 90169483231246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3539291) (lf 747680005542428694) (lf 1335435)) (node (lf 129753781928076) (lf 1135033558995271782) (lf 129753781928076) (lf 129753781928076)) (node (lf 122609439695047) (lf 102260621656118) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 1022401787874983958) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593105863934074886) (lf 11677319173) (lf 8560036937906308562980) (lf 9961593105863934074886)) (node (lf 33538930286613) (lf 131953878499386) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788998) (lf 9298086856935755857978) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 679987) (lf 124809335062566) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 1144009971924451374) (lf 122058541875260) (lf 2214797335)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446862) (lf 9372062995410194464846) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2072827) (lf 1859806) (lf 2072827) (lf 2072827))) (node (node (lf 12148088997) (lf 1026933973664432206) (lf 12148088997) (lf 12148088997)) (node (lf 7047028805) (lf 9371981913024715604014) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 9371981940512506298464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408175) (lf 108861181181966) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3457383) (lf 114359276273686) (lf 319495)) (node (lf 105015240155303) (lf 102266258800686) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 1144027563506122806) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1022405086678351898) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 688133) (lf 6789194543922755797030) (lf 5436088337)) (node (lf 31339772796967) (lf 117661569302606) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1080966172667232314) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 124806918275128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 1135006071070359604) (lf 14765506622) (lf 12416458905)) (node (lf 12752191648) (lf 95663551856686) (lf 12752191648) (lf 12752191648)) (node (lf 123710025179345) (lf 1144037459110920276) (lf 123710025179345) (lf 123710025179345)) (node (lf 1720444884832141374) (lf 720652910220017676) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1035920284480454790) (lf 126452897726548) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 8264979113515059462196) (lf 6107537483) (lf 6107537483)) (node (lf 108807456308923179341512744) (lf 9298276037806919712880) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309881) (lf 990876590349172756) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3424627) (lf 101165404979226) (lf 1646727)) (node (lf 1450033) (lf 113261777895476) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 131948912263222) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 1022418281220735008) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 16107044871) (lf 8560172046994641551398) (lf 5570224147)) (node (lf 11511025036863824265240) (lf 16912449620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 927853679062138956) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 1859644) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911067) (lf 138547525812278) (lf 122060556255302) (lf 4093911067)) (node (lf 97926681115941660810297348) (lf 8412634127599762243630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811075) (lf 1135024762163773526) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 122060555780108) (lf 3227913) (lf 3227913))) (node (node (lf 12416524455) (lf 1117010364392734806) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 1135006070466052148) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 124809469067276) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 7305658332095684329492) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 8560262109091584475156) (lf 548875)) (node (lf 12550758539) (lf 1117018059967332357) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 9371972909123995729972) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 124804502355988) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 3359103) (lf 101165807632416) (lf 13624270987)) (node (lf 3959857203) (lf 16107044918) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 7600977394952135344186) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 124809469263908) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 98966046916740) (lf 95666437783598) (lf 120958627577912) (lf 98966046916740)) (node (lf 105015911276699) (lf 136354475212896) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 1008919572671791182) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641107641) (lf 124809335472216) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2885984291) (lf 963882479369502796) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 1080959575597465646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1144039658134208602) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 91268994875406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3440993) (lf 96767089967126) (lf 1597603)) (node (lf 34637904994347) (lf 1135039056419192944) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297862) (lf 1135009369000722486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 1022413882503069718) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 12080685108) (lf 96768029491236) (lf 7600842263877932630150)) (node (lf 11363446580124630417428) (lf 113263388508236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110882003) (lf 1008908577555513402) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007267) (lf 11140882470) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 927840484519739397) (lf 13153894460) (lf 3825410069)) (node (lf 69823216672815) (lf 139654620758136) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621446862) (lf 1035945568885194836) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 208915598884972) (lf 6051198665889813790732) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 8412526037914533249156) (lf 1135020364721520718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 9372080992216517935150) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 9298194966416557129828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 14765113358) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3391851) (lf 14899396630) (lf 1368199)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 138546787287094) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 1022425977399590938) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 14362001415) (lf 828753594928267302) (lf 11879456911)) (node (lf 31339772698647) (lf 126457662455886) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 8855446063959214129210) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 138003608961080) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 102263507337270) (lf 108864805060676) (lf 1269787)) (node (lf 1597507) (lf 1135002771930923054) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 1080990361923141716) (lf 123709890961569) (lf 123709890961569)) (node (lf 1148555360443678942) (lf 91268860657676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2751782949) (lf 136347495596039) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 9297996781644673400884) (lf 13758980291) (lf 13758980291)) (node (lf 128108608659657) (lf 1022399588180606988) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473723) (lf 6493974571253223391252) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3375481) (lf 122056125939738) (lf 1646725)) (node (lf 11216124826914795094032) (lf 123157382692916) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906966728) (lf 1080987063388209206) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040714415) (lf 1022425977802244128) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 16912449541) (lf 122060555993126) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 125358687682646) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 1035940071327039564) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 15235268670) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214764557) (lf 139647037456438) (lf 127556637229126) (lf 2214764557)) (node (lf 8412634141899923931268) (lf 927837186790375470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 9150611998930776129622) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 5903624714399380570126) (lf 3195149) (lf 3195149))) (node (node (lf 15637749925) (lf 1144031962157006934) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 8486466143189543338036) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 1022405085873045518) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440973) (lf 7010591491709087449108) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 14765162516) (lf 1204357)) (node (lf 11879620749) (lf 1144039658134208517) (lf 11879620749) (lf 11879620749)) (node (lf 12322920480632667160590) (lf 9371981916323250487348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958059) (lf 1022431474555158548) (lf 1958059) (lf 1958059))) (node (node (lf 5167521805) (lf 3473791) (lf 107762877497376) (lf 5167521805)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 8412634134196832010298) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1085498367919390896) (lf 1022418281623388198) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546404981246148614) (lf 1026916381478387758) (lf 114361557975096) (lf 84023517546404981246148614)) (node (lf 1126004372998078618) (lf 131956697071716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16913268957) (lf 1080977167783510094) (lf 16913268957) (lf 16913268957)) (node (lf 1121531563521802424) (lf 15235481688) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476967587) (lf 1080976069681348684) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 8855446057362144362542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1144040757645852762) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178789) (lf 101164599672846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 303109) (lf 3375461) (lf 101165136543766) (lf 303109)) (node (lf 34637904994319) (lf 1135043454465704056) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 1135019264605519926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177933) (lf 1022431474689376278) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 442375) (lf 855774093315112996) (lf 1140973581)) (node (lf 134702591025317) (lf 123158993305676) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 1144016568389894202) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1022424879364341808) (lf 2023651) (lf 2023651))) (node (node (lf 5973155865) (lf 98964972716084) (lf 122060286918716) (lf 5973155865)) (node (lf 140200551866543) (lf 7527082325669036064814) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556769360) (lf 1144031961552699476) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548161054703836) (lf 990873291277369356) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 56628540137507) (lf 1144027564110495822) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399365) (lf 98962086740020) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 9298276031209849946212) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 5903633724897170210836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204817) (lf 3285391) (lf 7674566195271317061658) (lf 204817)) (node (lf 105015105872015) (lf 126455514972206) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573321) (lf 1035945568885194806) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735119) (lf 124809334964250) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 1106010) (lf 101166210285606) (lf 14026940557)) (node (lf 34638307581975) (lf 139651802185806) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 9298185936127558189114) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 16845832248) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 8926167094) (lf 8560262135479863541828) (lf 102264984453258)) (node (lf 14161584323) (lf 7896044228741662457902) (lf 14161584323) (lf 14161584323)) (node (lf 8302034753247350751392) (lf 1144046255204073556) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9408965512754617893054) (lf 120955674787852) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3288670245) (lf 117656670388310) (lf 3288670245) (lf 3288670245)) (node (lf 927853687049044106) (lf 8486421107193269551156) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803301) (lf 1022408384273760268) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3473785) (lf 104463939911706) (lf 1384601)) (node (lf 11879702697) (lf 136351522422836) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906933904) (lf 1080989262411497526) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 1044959918857977888) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 17046683653) (lf 8560118009296671146032) (lf 14161207443)) (node (lf 136901614280873) (lf 138552827412566) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043033) (lf 1026932871938129996) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 1022431477910601798) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281669750804) (lf 963872580610506759) (lf 14765654096) (lf 1279055281669750804)) (node (lf 1630279) (lf 9371873826633658515502) (lf 1630279) (lf 1630279)) (node (lf 13134568226422340206660) (lf 9150666042126304673878) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3293455) (lf 6124994650483552600078) (lf 3293455) (lf 3293455))) (node (node (lf 1400875) (lf 131948912263175) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 1008905279020679220) (lf 130306960629957) (lf 130306960629957)) (node (lf 892971) (lf 1022431474152505358) (lf 892971) (lf 892971)) (node (lf 3408207) (lf 936830091722719252) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 7969714098252183502870) (lf 1204359)) (node (lf 96768433094796) (lf 1080990363332509798) (lf 96768433094796) (lf 96768433094796)) (node (lf 131405666967751) (lf 9298276004821570879540) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 1044959918052671508) (lf 2056363) (lf 2056363))) (node (node (lf 918813498284261508) (lf 95666571689989) (lf 14765260832) (lf 918813498284261508)) (node (lf 1482805) (lf 12482986042) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 927843783457488954) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 1022425978204897318) (lf 974931) (lf 974931))) (node (node (lf 117657945956486) (lf 1116988374160179246) (lf 14765457464) (lf 117657945956486)) (node (lf 4094124085) (lf 131956831289446) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 9371954909019137376334) (lf 123710025162959) (lf 123710025162959)) (node (lf 1024123) (lf 1802339) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 1144026464464650316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 9150611976940543574062) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1135043453861691482) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211559) (lf 990896381156114446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3506533) (lf 7674701301061115166742) (lf 1351813)) (node (lf 91277957943849737030778894) (lf 1144052852273938439) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 1008919572671742006) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941733) (lf 1044959918186889238) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 13691297868) (lf 118758262374436) (lf 2214731789)) (node (lf 1098979476296319124) (lf 136353133035596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 9150548933142830039098) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 138003608895536) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 1080962875541815348) (lf 1818684) (lf 14563877015)) (node (lf 12819243169) (lf 9371756733043346669614) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401054597152) (lf 136347495645268) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054703836) (lf 693631312455745548) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88859811120682653817520134) (lf 6040485895) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 1144013269854765108) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738633) (lf 9372026979807314968678) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 6493947549655459119124) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 91269800181786) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595473) (lf 1144031961552699446) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 16845586458) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 15435874309) (lf 11140562982) (lf 1204243)) (node (lf 31339772813353) (lf 15301640276) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 9372026955618059157562) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 118753900298300) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 131950321729590) (lf 127556503011396) (lf 102264984453258)) (node (lf 55531042021443) (lf 9150422825756193669166) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013430876934635680) (lf 1026938369496268886) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3514795) (lf 8560172032700990390284) (lf 3514795) (lf 3514795))) (node (node (lf 7046832169) (lf 1035945571099918422) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 9371873829932193398836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899561) (lf 1022425976460066828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 990882087907393556) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 122060555894810) (lf 1006739467)) (node (lf 16174686377) (lf 13690830902) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 1135033558256894006) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 1022408385884373028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 810743599364210734) (lf 104465416306736) (lf 1220629)) (node (lf 1531963) (lf 15435874394) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 9371972922318135263308) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1693419988264484952) (lf 1044959921408114758) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6509830169) (lf 1080966174076698682) (lf 122060556402776) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 1080959575597416494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 9372081014206750490710) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 6493974567954688507918) (lf 3326229) (lf 3326229))) (node (node (lf 1433771) (lf 1026943869403299936) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898132676) (lf 1116991671688183860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811083) (lf 16845488142) (lf 811083) (lf 811083)) (node (lf 3342673) (lf 990896381558767636) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 107762072190996) (lf 90119)) (node (lf 12550791339) (lf 1035953267681312868) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 8486529193584326639668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941731) (lf 1022408384810631188) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 3473789) (lf 90170691190816) (lf 13624254603)) (node (lf 16174686353) (lf 15033172022) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1135043453861691446) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1022431475628900388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 927837185984806917) (lf 14899609648) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 125359358771296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064394) (lf 9372062994310682837068) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 136905775456473) (lf 124809469624400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 123156108083344) (lf 1144016568389681159) (lf 1818844) (lf 123156108083344)) (node (lf 127007486173379) (lf 9150548926545760272430) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1035953265466703962) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293463) (lf 7305658328797149446158) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7674593214670058078230) (lf 1597579)) (node (lf 129754184581260) (lf 1144040758115811430) (lf 129754184581260) (lf 129754184581260)) (node (lf 122609439694991) (lf 1008908577555300406) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533805) (lf 1022405086409916438) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198713999) (lf 11678031918) (lf 91270471270436) (lf 113811198713999)) (node (lf 31339638464533) (lf 136351925076026) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 9371873833230728282170) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13651140118577370775602) (lf 124809469280294) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3825410071) (lf 98964972421172) (lf 1044939574134423612) (lf 3825410071)) (node (lf 34638576148527) (lf 138554572243056) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269340878) (lf 9372081009808703979598) (lf 123160269340878) (lf 123160269340878)) (node (lf 2089211) (lf 2056414) (lf 2089211) (lf 2089211))) (node (node (lf 15369314469) (lf 1035941172919189582) (lf 15369314469) (lf 15369314469)) (node (lf 5973352521) (lf 9298239972726016966702) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 9372026976508780085344) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440943) (lf 114358739402766) (lf 3440943) (lf 3440943)))) (node (node (node (lf 581639) (lf 3178857) (lf 118757322850326) (lf 581639)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192721) (lf 6040485942) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 1022413882771505178) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 1106004) (lf 990888686185218086) (lf 5436219409)) (node (lf 31339772796951) (lf 13825163342) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 1116994970223067194) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 1022421581366280248) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563942553) (lf 1144013269854748677) (lf 14899724350) (lf 14563942553)) (node (lf 12752126112) (lf 1026916379263418414) (lf 12752126112) (lf 12752126112)) (node (lf 123710025179297) (lf 1080989262411497556) (lf 123710025179297) (lf 123710025179297)) (node (lf 1720444884832075838) (lf 990879888347234316) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1035923583082487942) (lf 131950321729620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107553867) (lf 8412553066105004310580) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487591464) (lf 9372081028500401651824) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359035) (lf 999883789603913748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3473779) (lf 855768595756974106) (lf 1187973)) (node (lf 62125695688745) (lf 12080283700) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 136347495645238) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 124805307662368) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 16107233392) (lf 108862791794726) (lf 3422773267)) (node (lf 11511308765289750364184) (lf 17046683732) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103972048106303450790821912) (lf 963882476215369804) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986798647) (lf 2056252) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111373) (lf 139646432886789) (lf 14765572166) (lf 1812111373)) (node (lf 125907840311491) (lf 9150503890549486485550) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 1144031961552732246) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 14765096972) (lf 3260681) (lf 3260681))) (node (node (lf 15637749927) (lf 1135024762902249558) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 1144013269855010868) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 1044959917515800588) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 990883187419037716) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 118757188632596) (lf 286739)) (node (lf 11879669925) (lf 1117018060839911524) (lf 11879669925) (lf 11879669925)) (node (lf 12322920481182758551622) (lf 8855473082258443518004) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958115) (lf 1022424877485293588) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 3383707) (lf 936836688792485920) (lf 11476885643)) (node (lf 3959873587) (lf 16643981366) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 7896125300132025040954) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 1044959919126413348) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966248267908) (lf 95666572001326) (lf 12348522552) (lf 98966248267908)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103322218701) (lf 1144027563506171982) (lf 139103322218701) (lf 139103322218701)) (node (lf 136904835801273) (lf 124809469689944) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422855203) (lf 112159112249420) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 1116988373153300526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1080990361923141722) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522845) (lf 7674638246268285353998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 828744798835245078) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 1144046255204073477) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 1144016568389681206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 1022418280549646358) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190414786694) (lf 12080701492) (lf 7010591500505180471332) (lf 927837190414786694)) (node (lf 11363464594523139899412) (lf 13690896460) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441748167) (lf 1080966172667183162) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 15235072038) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 98964972666932) (lf 122059078811708) (lf 5972893717)) (node (lf 12819325103) (lf 139654889193596) (lf 12819325103) (lf 12819325103)) (node (lf 139652943757518) (lf 1080981565829988436) (lf 139652943757518) (lf 139652943757518)) (node (lf 1711436586065690684) (lf 6789068428839538032652) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1368103) (lf 1135020364855738446) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 837768490630168628) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 9371981942711529554020) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 1044957168870948878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3457387) (lf 127553416003606) (lf 1630343)) (node (lf 105015105904807) (lf 11677679662) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858317001) (lf 139646433132598) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523735143) (lf 1022431474957811738) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 14362402902) (lf 7674674288259443916838) (lf 14026940559)) (node (lf 34638307680295) (lf 131955220676686) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 1044959920468590648) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959644171) (lf 112159112134710) (lf 7969930296323065118788) (lf 3959644171)) (node (lf 4765294659) (lf 1144009971319881774) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 1117019159478976596) (lf 123709890896033) (lf 123709890896033)) (node (lf 1148555360443678910) (lf 96766418878476) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3288670247) (lf 139646433132549) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 9371783757939645825076) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1022401787203895308) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 6789122476433113088020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3408249) (lf 1044919782925107226) (lf 1253521)) (node (lf 1369155862660448272) (lf 125356405981236) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8265082710607389065360) (lf 1135030259721961526) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762097385646) (lf 1022431475360464928) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 16912523388) (lf 14765309990) (lf 14161191059)) (node (lf 12416622761) (lf 126458199326806) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930391) (lf 1080976068271833164) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 1022425980218163268) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093911061) (lf 918836587491065914) (lf 8560262142076933308496) (lf 4093911061)) (node (lf 1026930679425286276) (lf 8486430111093989425198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 9371972927815693402198) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 990873291411587086) (lf 3162383) (lf 3162383))) (node (node (lf 12416589993) (lf 125351037190149) (lf 12416589993) (lf 12416589993)) (node (lf 130306960662733) (lf 8855401024664405458996) (lf 130306960662733) (lf 130306960662733)) (node (lf 909421) (lf 1022413881966198798) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 990893083023835156) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 14899380244) (lf 1335429)) (node (lf 15906250917) (lf 1144039658604183652) (lf 15906250917) (lf 15906250917)) (node (lf 114912858300615) (lf 9150666023434607001652) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 1022435872601735188) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 114359947362336) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 113262180548666) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 8855355991966666555450) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085498367650955440) (lf 124805710315558) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118207768879251) (lf 1035923580733145134) (lf 999917876880801848) (lf 118207768879251)) (node (lf 1126004372998013082) (lf 136354743648356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138553499295948) (lf 1117005965339344974) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 16846094424) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013838499) (lf 1117004865827602437) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1117024657037197402) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 120955809005582) (lf 3195173) (lf 3195173)))) (node (node (node (lf 565253) (lf 3391845) (lf 855766396733718550) (lf 565253)) (node (lf 25841409253391) (lf 1144050653720461432) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1144026463994478646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 124809334931478) (lf 1974509) (lf 1974509))) (node (node (lf 2214731791) (lf 1105974) (lf 11006345252) (lf 2214731791)) (node (lf 134702322458773) (lf 125358016593996) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 963872580879171642) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 1022425978875985968) (lf 2023635) (lf 2023635))) (node (node (lf 10268893333) (lf 1026919680013271092) (lf 14496235580) (lf 10268893333)) (node (lf 139650796044462) (lf 810743596075876398) (lf 139650796044462) (lf 139650796044462)) (node (lf 193520556769312) (lf 123151745499220) (lf 193520556769312) (lf 193520556769312)) (node (lf 139105000128748) (lf 8559955859918876213260) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 56628540203047) (lf 117653516222469) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 1008905279020384308) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 9372063007504822370404) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391797) (lf 6789077440436839301140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335889) (lf 3375473) (lf 7969714100451206758426) (lf 335889)) (node (lf 131403384938639) (lf 131953073193006) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595529) (lf 1080981565829988406) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735087) (lf 1044959918455324698) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 15033491552) (lf 855775192826740774) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 14362001492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 9371972912422530613306) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 124807320944700) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403070090) (lf 8926216246) (lf 118760409858116) (lf 10403070090)) (node (lf 13624729795) (lf 837765194242801710) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 1135043453861691476) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 9395732492) (lf 3162371) (lf 3162371))) (node (node (lf 3825541157) (lf 1008923973335646294) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 8855355988668131672116) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1022418279878557708) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 87970862596116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646745) (lf 3506553) (lf 108861986488346) (lf 1646745)) (node (lf 11879702673) (lf 138550545711156) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609772716176) (lf 1117018059967332406) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722499121) (lf 10738229280) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013756563) (lf 17046741118) (lf 101166881374256) (lf 12013756563)) (node (lf 16711622825) (lf 139652339056726) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930377) (lf 1035940071327088716) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 1022435875957178438) (lf 2039929) (lf 2039929))) (node (node (lf 1279055281267048460) (lf 102263507599418) (lf 1044957173300133968) (lf 1279055281267048460)) (node (lf 56630151028807) (lf 963865983540953134) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134568226422340206628) (lf 9372026971011221946454) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178773) (lf 7305586271203111387150) (lf 3178773) (lf 3178773))) (node (node (lf 3959808043) (lf 136347495645189) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 1026919677798596660) (lf 121509793800333) (lf 121509793800333)) (node (lf 909411) (lf 124809334865934) (lf 909411) (lf 909411)) (node (lf 3440975) (lf 120956211658772) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 87970996813846) (lf 1335431)) (node (lf 129754184630436) (lf 1080990363466727526) (lf 129754184630436) (lf 129754184630436)) (node (lf 114912858267791) (lf 9372080995515052818484) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 9932922900) (lf 1663147) (lf 1663147))) (node (node (lf 43433863553039) (lf 113258757996549) (lf 14899478560) (lf 43433863553039)) (node (lf 31339638579237) (lf 123157785346106) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 927843783860142138) (lf 48934106587207) (lf 48934106587207)) (node (lf 974899) (lf 936839988602601510) (lf 974899) (lf 974899))) (node (node (lf 117657878806662) (lf 1135002772535476270) (lf 14899675192) (lf 117657878806662)) (node (lf 68723570860085) (lf 136354877866086) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 9371972923417646891086) (lf 140202833862871) (lf 140202833862871)) (node (lf 1040507) (lf 1859804) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 113255335444485) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 9371972905825460846638) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 1144050653250650202) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227943) (lf 104463134605326) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3359079) (lf 104463671476246) (lf 1613957)) (node (lf 97318524510375) (lf 1144052852877934716) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434569) (lf 1035941170838618166) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484301) (lf 10067140630) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 13691314252) (lf 14765293604) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 138552156323916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 9298122885732774887482) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 1044959919931719728) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 1080962874132037639) (lf 15570108476) (lf 10805780629)) (node (lf 12416589985) (lf 927837185984872494) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212121) (lf 138546787336276) (lf 123710025212121) (lf 123710025212121)) (node (lf 2089087) (lf 990876589812301836) (lf 2089087) (lf 2089087))) (node (node (lf 127005338427555) (lf 125351037140997) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 7600896326860307644468) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738601) (lf 9298276032309361573990) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 6789095454835348815892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 3482023) (lf 96767358402586) (lf 1187975)) (node (lf 8781505959783715651726) (lf 12080037940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 123151745499190) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 1022407286104293408) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 15436144742) (lf 7674701309857208188966) (lf 1543675923)) (node (lf 66524279136309) (lf 15435874388) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865689) (lf 9298276008120105762874) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 124809065988156) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 136348368306230) (lf 114362497499206) (lf 102264984453258)) (node (lf 55531042054213) (lf 9297996778346138517550) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 1035945568885227606) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 108861046964236) (lf 3383707) (lf 3383707))) (node (node (lf 7046897705) (lf 1080981567239487574) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 963869282075836468) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803273) (lf 1022431474018287628) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 8560027921910960783380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1812062219) (lf 3375485) (lf 14765211674) (lf 1812062219)) (node (lf 1450129) (lf 13825065014) (lf 1450129) (lf 1450129)) (node (lf 6107619411) (lf 1144040757645852726) (lf 6107619411) (lf 6107619411)) (node (lf 111225344864161882050265136) (lf 1022418281489170468) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5704425491) (lf 95666437537838) (lf 108863462883376) (lf 5704425491)) (node (lf 34638710399003) (lf 16107044954) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570648) (lf 9298194953222417596492) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1693419988264484920) (lf 15235334214) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6509830161) (lf 1116994971095728186) (lf 1044956074325377112) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 1116988373153251374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 1026943867054456922) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 7674566188674247294990) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 1035951068658057312) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 1135006070466101300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811051) (lf 1022399588717477908) (lf 811051) (lf 811051)) (node (lf 3375445) (lf 999903580813508628) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 108861583835156) (lf 155659)) (node (lf 11745452171) (lf 1080989263820882020) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 8855464075059188760628) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 1022413882368851988) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 3506557) (lf 7674638256163890004000) (lf 10403045515)) (node (lf 1466419) (lf 15301640246) (lf 1466419) (lf 1466419)) (node (lf 117661905731730) (lf 1144050653250650166) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507057856721) (lf 1022435873675477028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83572884127876) (lf 927837189676056622) (lf 127555160834096) (lf 83572884127876)) (node (lf 94905178115550791936065562) (lf 126458870415456) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547387064346) (lf 9372081008709192351820) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 136905775325369) (lf 1044959922079203408) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1335331) (lf 112155823800325) (lf 15571058792) (lf 1335331)) (node (lf 127008023044291) (lf 9371909855430677545006) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1080989262411497562) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326231) (lf 7674593210272011567118) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3375457) (lf 990883187553255446) (lf 1335443)) (node (lf 1433647) (lf 1144040757645852679) (lf 1433647) (lf 1433647)) (node (lf 131406606491847) (lf 1080966172666970166) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194637) (lf 1022407285433204758) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 11678048302) (lf 6789194542823244169252) (lf 783705509597364358)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511405016791359471638) (lf 963872580610719802) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 138003608813606) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 12751192124) (lf 5972893719)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 139653010940118) (lf 117653784674388) (lf 139653010940118) (lf 139653010940118)) (node (lf 2056379) (lf 15571116136) (lf 2056379) (lf 2056379))) (node (node (lf 125906229469349) (lf 1080977167783411717) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 9372026949020989390894) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 9372063005305799114848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 118756785979406) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3309929) (lf 122060555862038) (lf 1171591)) (node (lf 131403519221927) (lf 113261375242286) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553310987325458780586000) (lf 125351037141046) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 1022418280818081818) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 14362001413) (lf 8560081975002093977638) (lf 9731956877)) (node (lf 34638441930791) (lf 123159127523406) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 1135009369000984634) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 1022431476971077688) (lf 16712114405) (lf 16712114405))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 127556100358206) (lf 14564139161)) (node (lf 104465954111648) (lf 1080959575597170734) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025113761) (lf 1117018059967332436) (lf 123710025113761) (lf 123710025113761)) (node (lf 140204310257855) (lf 87970325725196) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1035923583015338118) (lf 136347495596037) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107521091) (lf 8855274923874838855732) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404901) (lf 1022395190134030348) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391803) (lf 8559982885914686996500) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3506547) (lf 936833390257602586) (lf 1253509)) (node (lf 62125695688721) (lf 117659824472116) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 139646433181750) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 1022421579755667488) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 16643981317) (lf 114360350015526) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 14362034262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297584074776) (lf 112156226519116) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 1022431477373730878) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093861909) (lf 139646903238710) (lf 1044957172629045318) (lf 4093861909)) (node (lf 125907840344261) (lf 927837186387722286) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 9298167937122211463254) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 14899314700) (lf 3293449) (lf 3293449))) (node (node (lf 11879653541) (lf 1144031961552699397) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 963869282344288308) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 15234859020) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 96766955749396) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 122060555845652) (lf 77978150488493595035746308)) (node (lf 11879669901) (lf 1117018059967332359) (lf 11879669901) (lf 11879669901)) (node (lf 100949364581849158054887438) (lf 9150620987438333214772) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056431) (lf 1130511268542185492) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 3408255) (lf 120957016965152) (lf 13624369291)) (node (lf 3691405347) (lf 16912449590) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 918836584605384762) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 15235055652) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256632912558071889926) (lf 963865986829303854) (lf 7674701319752812838968) (lf 10256632912558071889926)) (node (lf 102816351084699) (lf 139653010145376) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553499295948) (lf 1026933971449757774) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933528) (lf 1044959922616074328) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2886000675) (lf 1026932874152804428) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 1135002771931217966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1117019159478976602) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 990888684574605326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106501) (lf 3490145) (lf 7674674279463350894614) (lf 106501)) (node (lf 34637904994343) (lf 1144046255673950320) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 112156226453558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 124804636573718) (lf 16175177957) (lf 16175177957))) (node (node (lf 927837190347636870) (lf 442373) (lf 8560118002699601379364) (lf 927837190347636870)) (node (lf 101716973740197) (lf 117661435084876) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1116994970223018042) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 16845684774) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 963869285229969460) (lf 13288128572) (lf 3825475609)) (node (lf 17114325179) (lf 810743594062610478) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1117010363385823316) (lf 1843297) (lf 1843297)) (node (lf 208915598884924) (lf 666609714691473420) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 56628003282983) (lf 1144027563976278094) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270279) (lf 98961684086836) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 9298240002412830916708) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260721) (lf 14899331086) (lf 3260721) (lf 3260721)))) (node (node (node (lf 139271) (lf 3506539) (lf 6493974574551758274586) (lf 139271)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573325) (lf 117653784674358) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 1022435873004388378) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 737285) (lf 990893084231794726) (lf 10805715085)) (node (lf 34638307680279) (lf 136353267253326) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 9371954898024021098554) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 12348842040) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 113254932594693) (lf 8560226106682844512324) (lf 6107389979)) (node (lf 13356277955) (lf 7600896323561772761134) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1144040757645852756) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443547838) (lf 828739301277106188) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825541159) (lf 139646903238740) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 918833286070501428) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 1022405085738827788) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 720657308266528788) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3424633) (lf 10335256602) (lf 1384593)) (node (lf 1450159) (lf 126455917625396) (lf 1450159) (lf 1450159)) (node (lf 8855378520966094717072) (lf 1144037459110920246) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 1022435873407041568) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 16912449543) (lf 14899527718) (lf 10403111059)) (node (lf 12416622745) (lf 131955757547606) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 1144026463994544204) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 1044942873944719428) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093911053) (lf 102263507550266) (lf 118761215164496) (lf 4093911053)) (node (lf 1026932878448541828) (lf 8855364992568851546158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 9298194958719975735382) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 8559955861018387841038) (lf 3244303) (lf 3244303))) (node (node (lf 15637815465) (lf 131948912263173) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 9298122882434240004148) (lf 121510062301325) (lf 121510062301325)) (node (lf 893027) (lf 124804099702798) (lf 893027) (lf 893027)) (node (lf 3490125) (lf 101165002326036) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 127553281785876) (lf 1597573)) (node (lf 15906250893) (lf 1144039658134208519) (lf 15906250893) (lf 15906250893)) (node (lf 114912858300559) (lf 9298239976024551850036) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 120956211978260) (lf 1859755) (lf 1859755))) (node (node (lf 13758472331) (lf 3539327) (lf 118757993938976) (lf 13758472331)) (node (lf 12550824099) (lf 12482936890) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 9298077849736501100602) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1085497268139327664) (lf 1022421580158320678) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83573018345606) (lf 1080959577006932014) (lf 118759604551736) (lf 83573018345606)) (node (lf 1126002723126591642) (lf 138553766936676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16913244364) (lf 1135020364117262414) (lf 16913244364) (lf 16913244364)) (node (lf 1121531562716496056) (lf 15235530972) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476983971) (lf 1117004866700378188) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 8486529190285791756334) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 1135039055815114842) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309861) (lf 1044913185855340558) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3424613) (lf 122055857504278) (lf 1155205)) (node (lf 34637770711055) (lf 1144052852273938437) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 963883575726948406) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 124809469149206) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 12483338298) (lf 104464611000356) (lf 3288473615)) (node (lf 828761849185206420) (lf 126457528238156) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415303) (lf 8412679170193105797178) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 1022431476434206768) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 1026919677798285319) (lf 14899970108) (lf 10805780631)) (node (lf 12819308721) (lf 8264952088618760306734) (lf 12819308721) (lf 12819308721)) (node (lf 193520556703776) (lf 125351037190228) (lf 193520556703776) (lf 193520556703776)) (node (lf 139105000128732) (lf 81373255860236) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 88858040197222780681601030) (lf 6040485893) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 1035926877187260468) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 9372081021903331885156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424565) (lf 7969669061156398088212) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598033) (lf 3408241) (lf 990879889286758426) (lf 598033)) (node (lf 7010555477762724118670) (lf 136351119769646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353743) (lf 1117010363385823286) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 10335576090) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 15301640197) (lf 120957419618342) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 737364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 9298194943326812946490) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 124807857881148) (lf 8121147495) (lf 8121147495))) (node (node (lf 12483518610) (lf 125353251864630) (lf 14765555780) (lf 12483518610)) (node (lf 8338874188302428700867) (lf 8412553062806469427246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 1144050653250650196) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195139) (lf 999903580276637708) (lf 3195139) (lf 3195139))) (node (node (lf 7046766629) (lf 1026938369496236039) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 9371864822732938641460) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388457) (lf 124803965485068) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 7010501419716539875348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646761) (lf 3539321) (lf 114359544709146) (lf 1646761)) (node (lf 16174686383) (lf 139650057355316) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1144039658134208566) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 15235022880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 17046683655) (lf 11811651632) (lf 14161240211)) (node (lf 16711622809) (lf 15033172058) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 1144026463994593356) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440164409) (lf 124809335324742) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1279055281669701644) (lf 1026922978548154426) (lf 14899871824) (lf 1279055281669701644)) (node (lf 56630687948871) (lf 95663552102446) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568224772871192612) (lf 9298276023513268551766) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195157) (lf 82472901722126) (lf 3195157) (lf 3195157))) (node (node (lf 3959775267) (lf 139646903238746) (lf 3959775267) (lf 3959775267)) (node (lf 130305886822541) (lf 1035926877187555380) (lf 130305886822541) (lf 130305886822541)) (node (lf 909387) (lf 138003608616974) (lf 909387) (lf 909387)) (node (lf 3457359) (lf 1044916484390223892) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 7231862349700968775702) (lf 1597575)) (node (lf 1062946280492531852) (lf 1117019160351539302) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131406606508239) (lf 102260219002934) (lf 131406606508239) (lf 131406606508239)) (node (lf 9224444023323630321834) (lf 15234924564) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 9060384773) (lf 127554087092256) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 125356808634426) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 8265069188806141919290) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 1022431475763118118) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 1135002772669693998) (lf 972881979022753852) (lf 1253401)) (node (lf 8389107771) (lf 138553901154406) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862863) (lf 9371981930616901648462) (lf 140202833862863) (lf 140202833862863)) (node (lf 1007707) (lf 2056412) (lf 1007707) (lf 1007707))) (node (node (lf 10773132748219717271556) (lf 113255738097669) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416069) (lf 8855473078959908634670) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 1144052852273938522) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260711) (lf 8560172033800502018062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 122887) (lf 3408231) (lf 107762206408726) (lf 122887)) (node (lf 105015240155307) (lf 98967723868206) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 1117005965339246646) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072813) (lf 15234940950) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 13825064965) (lf 14899511332) (lf 5435957261)) (node (lf 1098977826827436180) (lf 139651667968076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068487) (lf 9371909862027747311674) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 15235153968) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1116991672560844852) (lf 114361960628286) (lf 12416393365)) (node (lf 104465954111648) (lf 95663149203502) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212113) (lf 139646433181780) (lf 123710025212113) (lf 123710025212113)) (node (lf 1720444884832141422) (lf 8559982881516640485388) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 783718705347707014) (lf 125353251864660) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 837768492375031860) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 9372063008604333998182) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 693635710502256660) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253511) (lf 3359091) (lf 828746997858500634) (lf 1253511)) (node (lf 8781505959783715618958) (lf 102266661453876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 125351037190198) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 1022408385615937568) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 16107044869) (lf 990896382766727206) (lf 3422724115)) (node (lf 66524279136297) (lf 16107044948) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 9372062984415078187066) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800663) (lf 15235514428) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813717) (lf 136347495350279) (lf 999917877820325958) (lf 2214813717)) (node (lf 55531042086981) (lf 9371783754641110941742) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1080981565830021206) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761))) (node (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 98962086985780) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803241) (lf 1022435872064864268) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 90169885884436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 1044957169676255258) (lf 9597722763)) (node (lf 1974449) (lf 688182) (lf 1974449) (lf 1974449)) (node (lf 6107586627) (lf 1117024657037197366) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510795824) (lf 124805576097828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5704687637) (lf 95666571755566) (lf 114361021104176) (lf 5704687637)) (node (lf 34638576115739) (lf 16643981402) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117012018962432152) (lf 9371981929517390020684) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1693419988264353848) (lf 16845946950) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1297089471455625232) (lf 1135009369605242938) (lf 14765719640) (lf 1297089471455625232)) (node (lf 98531217821735768226848774) (lf 1144009971320127534) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705543946405) (lf 1080987063388209242) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211543) (lf 87970459942926) (lf 3211543) (lf 3211543))) (node (node (lf 1532075) (lf 1144037459580928096) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 1144013269855060020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 1022401787740766228) (lf 614443) (lf 614443)) (node (lf 3391829) (lf 104463537258516) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p34252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12471c80471bee3a9c025860f0c36011c12d8ecb11fe3aea753c04b1d4d148e96784510a46183c023861b0096096c0248ed31d8239046fd8eaf11ff0b2c11888fea5cf037408845238e4a01e42798522a5cb04ec08b52e389ee4b8623480788f7b21c43de486390e2218c35247b591021ed23b6c8790ed94b7e434878ea5bb210c3e5480d8dc6128c406858e8ed721ec3b552db828a4b6606a8078a5af183c96ac27f0d1d4b4e358860f0d52177434683b90e1d4b4613f8348a59f143c78f45238a463c92966c7fd09254b2e3ca8760a59346743dd44e989d21d9602d8765102d4b1e9638762902b112c40a92c790d21fe250cca15143201e2962c0cd00f14b0e0a3807882b309dc1a3415782b200840ab52c1850a0a0c03c52bf84e2197c12e5275a4ea463a932c7250cd2499295ec7cf0fa6208a95dc7250dde19843a652b98e420c9c417528da51a1d32405c87110154ade2f09188a56b051c0f680d900f1474e390814f23a54ace3e987cea56309bc12c52af84de0972956c7bf10872174421521b8e420c9c90d488b871216823a0c88b0f8a1c743a0869d06014aae4148534a553470c43e51bd8e4e46f2953c88110514a961bb8efca54721f43f8c88d0fe1487e2b0921ea5431b74326873ea53f032c054529d86ee163a925c81b249546f68de83108e6b18c439a529b88a210ba94cc3c907f54a5e1db8078a52b10dc2d4868ca36b11f428247378e4e1cdc39c86af23694a4e3b2805a8f8720943e1529188fa1292947c6330d194a3635b8310a517191c39f52898cbe1a4a426c84d0c014a1e32d874aa50b1bc43a547598eb221fa90ec43b0cfd1d76445875d10fa487291bc71f0c5a48da941c727040a0cb418a5281840a187a91ac71f103648d4925527f8e4e0814199866906221adc3a95235a46a206293ec88d1031492e38f85090a0e17dc92547458e3a1d1293dc07100ea061293cc6530e8949de32d8750905f1b843a1481b8e36222c447875d0eb221f440d92768eb71d6c417520b80b6482c17552778a1249d62f8872aa4e703bc08e52418c8e490227ec515230913e627c807509f9132e39386f1065e1d3a262c4cb0d6a1312938c6550e3a1b841958740a4df0f441e7802ca4db1c74395922924d71c7436e864d0e81164e2b08592a4d315a433183890de6169a933c3c923e94996199874ca4c707940ef8582a4c315a42b681c090931d7442486008e631cc492fc60110fa2234424525d8c6a47ec10e8271038120863ad8820a4b71c7439591ab90fa1d7440c888b23554966440881aa4af18943239239a4721cfa1e6c3cd079600b292ac73f08e311c440d525380520552928c63f0439493e2d58590a49b4894448524b8d361cfa924c56b0ada00b2923c6df0e7d491644287ed90ba1fb2921c50d0c7a1ce2920c6e10e7d48fe33d923d90fe220442b523ba31621528fac64123e948e638e9237911648d63ae887d0e5548ce32392318e3a1d02917c199038d48b6102825ca457159c31d91f4a453484c44552278f4a48964388840a44707d411c52218c26183c188484b9096180290fc3770b252036421885d1019487638f872ea4370a3418052198be617fc33f822d0821485e0fa828d06111cfe38e873ea42b2064909c88d10f91e9e42e87a6a42306fc33281c2a41f012c0df866523bd4836174805b24171f043b2c8530ec948261a7838c848f012c2cb824703810b0601d81df032206aa15bc2b70d5e0b02121c04b03c2090c0df40ed81da03ac361520785220c42902c0390d920432901c6b70d82130a900c4ab09661b0a8ffc039027e01e28f6c59b076247b28fec04d06aa0f241c551fb83c2077c10e51f98c7218cc2f2442388460d541c551f78bc647dc1c8838f08320d3c1fd51f787560eb41fd45e38846178a8fac72703fe187a8f9c66323e30f2430f51ed809647b2082c0e9020947be074813f02091eae3d58268a3db070c015838e897b12fc25e86c2a3d70eb420c8472a3d301341d88078a3cf427c33b9094a3cb00dc07482b10209478e04d91e18c8208723d5c7ab0f2b21ec3ca51df83be012c0c881c2a3bb090c002c04b03c20712000c00b000a000402d83790ebe1f7e43c87dea3b71c9437491d488bb117403c51d98eba21f439851d78e361f143e6875d0eb621f441085090be21cc28eac66906621d328e9c3070d46142a8e8c1ff0446087418b808101a2026a8e7c7230c6e1b2c39a51cd85ea0bdc03c51cb877601e28e4d1c90e6221f43ae87c510be0c042fe86a4a39317bc2f986a50602471e43188710f91471603684fa909f1fbc300875b109d470e44687c4a3831c7414686e10612467c3a051bfa34a14ca238c759111d11ae235807108e146f63578734a3771c9c0ff83148f8f1c743e387cd0eb21d6c44788210e7e17dc28451b98c7e08828dbc0ff092546d63058310a36718f428851b185220afa8d7c5670b0146b63c088690edd46ae38e8653078a1cfc34d8504a3530bc415d51a7876a1c3a8d2d18b104d468e36291a18e4618fc39a519f911e467644087c6a3370a2c18051998e461cd239dc7230c7e1cea8cbc3b70bd1465610e83370571464e38e881910361d743ac887d111e1cac2f6873e909722044255191851a0c1a8c7c71f08f614128c6c34f07561b1c1b6518b911a222a2f1c355072517862f080770bc5) (ReplayFast.packedGroup 6 0x21e602691f690e30c9c8e0486f8d6a4c3a434c72725ad219e0b68f3a90cb1c848cd485f80824b9a42ec63525d9216e38e905090a71bb499148518e3e46d241ec325242d20be38e882e860b1c8418245738abe15ca2c7c5610b1d067e019819e86c300d41b04363806a0d8a04ac02f0129044e020811282230104088410f8082043a080c0310201027e01f809e814300fc05040a3807e028a0dcc043037106ee02181ba836f010c0db48358e4246421bdc04506f50df6022837c86f301141bc437f808a0dfa3a1c71d0e8516462b085908fff22043ff4831910220d23b3c88d0ecd201e446883c8fc7223440347db90a61f6a3cfc8530f3d1ebe42987ae8ee3214c3b847d990a61f8a3e9c8690fb11e76434879c8f0321a43c047b98fa61ee23c6c7d30f19203e418880e900b20c440247ef90621fba3c5c8310f15213642e884c908f217442d483790e221ba3dbc8710f6d200643888008fbb21c441b47d18fa21f723fdc7d10ff51f9e3e887e6904b209442347b1904a1ec23d0c8250f411e5e4128796801f21ec00747d790f61f5a3aac8790ea91e6643c87988d4b219c352476990ca1a923b3c85f0d491806428860080b71da402d47618ece016a3afc76100b51d5e3af805a801f1d5c007534786be18ac1ee8091044606742bb47cf8f9e1f4c44b9230a49f19142b0924ea4f31c7493c43018e420c02184c72106110c0e3908302860f1c84183472b8e361caa284c71f0a11141638f85048a0f1c7c283450b8e3e142a2bac55f0ae915de2af8576a66f013499b5333808e4cca8d3c635234d4b9602492e4a6171c9498552cb8e4a4b2a94fc047253d4b1e2b492c6a643114499053198c664c62983c633260d148e3918522a57f07ec95f52778e4a49da39ac7230e694a1e3929286a50b1c94942522f809648ba123c1e1048d483e0ef920ea423012c90852638ace498a904c04d241149460ff9250a4e7012493952438e46490a9a2c653248d481e39392068bc701342f14423809a108a8f7c03923dd47b60f291ec820b00e408251e5827e47928eac72523a906fe02581be8383012c0e041c38096070a0e3c04b038d0e3e026838e872701341c9438d809a0e321c5c04d07150e4602683908e9f1c943a7474d8e4a1d323a8c7250ea11d2e392874a8ea71c943a941c58096071218cc7270631026e01b809a833715b40cd43578ad60d5a085c0390215041e01c81068157011c05540af808e02ba2d3c5690b4d04660248118823b012408e411b8092046a056c0470159029e02380a68153011c05441098072042208bc049022d043601c810c8b07159c2c145878ace161a2d2c5690b49168e2b485a28b4315a42d041ab807606aa1b5c03d06d50da601e836886df00f41b7436d807a0db21b8c03d06e10c46393831086271c9c18943158e4e0c5218bc727062d16162b385848b13159c2c447398e461ce2399c7230e65105e0238416a65b1c6c996531d80764c7230dc62f0c3549860259260a31b00f48c65343865e055a3aac755001d1d8e02d876310d21eb41365341814e022499fc08b0c3d4cf630b820b04121b0c99dc483090a00b299cd091226214c489a4417819a105c9995337882a0d541c653358d561acc3875333811602a2998c0470096096a997c6c70ba61c3a996c71f0e3a367a445c6ed0cba15a42e6888aa657013426253178ada185c0d5821ea34f0a0498b4f9d9f3a08c487045818d8e469c2c047198dda131c35687128e2f1c5c3538718a653156c71cc4f51c714c9e0af816b1e794c9609d81390e254c8e27984c8a64319741e48430a63f13cc262531d80c200740d5531b8032006c0aa53198cba114434953178cba116c34947c58e361f1298ac14f13ed4c4e8c58832a6230ca41928966a54f158432886e526211d060fa83290e8121fe953887ea62306d42c847418caa1c6c3a0520d82564832987c6ad095e1c4a986c6290e5b1c6c39652fd8ad24bf2985c6e925954c2685a8ff9054a4432983c037007a11842025305878a463a981c1651c854c0632e868ea5ff197422b84328e5f1c6c397519b83ea466a97ec5cd0dd64b1a97dc1ad25f3098c11c52f79faa3d1c0b29058a427197422b8692a3b3173432c868ea0a311f428347418e5a484c3a047f790ba1fda7a1cf3b1e8605948284f3b82be05ac79d47c5a3b21f1297ac4ad0d854bce39081f5064a0c02978c94325df0bc415b52ed84fe0892975c6130d254ba63d387caa38f471c35252df8a36156296cc1cb1d514b5e120824906314b4e01e915aa59f197422b868ca597196c3a652c78cb2168a40cc819111a209c2994eff8dda13b43874ebb8cbe09dc347484184fe210230dc5670c35210601b803b04491fd642088710fe9186e36385d30b01148e291803700764b5c30d8ebb0d16087a41cc85d10713aee3078eba9da721a43b1805a9d974b1c02d45238c1e148c75dc27f0d253abe02d92cb033d3a9e41b8871110523fe96d88ff0e253906408877d90f21df271cc4f700f1243e421881e91ff050c96c4861910221843524523a5ae4b4c47f86b10d52148c389868b121e47326fbd2df0f01243e78a8ec10d721ac430d860f0092011c025804d1c8237ec757825b1dfe1324118849f121d1dde43d87768a47148c47fc46908ca4b3a3b9c7b1104a1dca291c70d0d16177c291854325c6)) (q (ReplayFast.packedGroup 6 0xd5c01654f181020552a77d1b3233153b632a9230a9d71edc15454e981fe0aa2a73c28928dd5396199820524ca1adc18c54e386260c5435b86130e9952d631594b4a9c30f0c1ee54df81fe125a6b9d2931ae5537636a8742890f03dc243802502a935ce40b84e49a5b537469684d91ae5537626b84d11aa1536e36f8742a9b303bc08c54d78d3617dc28254d5912a221c3a285ed0e55534e6508439192953460ce8574a99f198c37983890b4153361de85eaa9970a2443154c98e8617e434e8308a98f0c744325449865e511ca249198a98b1b5c43154c381aa0612a60c6cd233152fe2f98306a8d351a418354bd83f60882a5dc1fb04b952e623d8506a96f19a41998752a96b0d7c2bb54b383520afa99ec291267a481aa58c3c50cae104aa57d26f0c3d4e563679394a95b1cac9148742a957088c1fa8588a9531ffc4475457863e053ca2b54a7a67a0c5a8c9c47b232552962769482a947113ca50c3c92817198ca05549f8c72527636791aea7d71b1c9f5549b8bf61412a4cc1572101525e19794958e9e1d4435b9220a9271ba43a7549180fe00b2a1bc669286d523e19794790ea152362be85e4a9171bac2d353ed8d8e4fb2a44c655173d521e375947aa8cb0cb4a325485865a09bc1a254838dda51ea8cac72b28c618843148bf91b0e0a440ff86cf0352465418854818dd251eaa3fc4d309495176146945ca8fb18b49c8547b8d920bc438954798c26481aa3bc1a90b0551d692692a6a8e71b940da92a7255b4ab416a54718dc24ffaa37c5610dca218aa36c291062551ae40d8742a8d317fc284420b84160c52a33c5a90b4551961029206a8c70c8439754618ece21f2a28c71b029e0c7ca28545f80ee01cc281545d85122f1a8d4c6c92351516e30e8220a8b311f423d8d2c86070a341815457a3ae0c0aa2ac13b0235514ea298c1706363362a29c321063e2f1aa28d1d71079513e1e48524a89b078c0e2544b80de01cc0c254498c06182c43d54478d4e1abc910874ca88b050c0c2806f05f1510e2fa873ea8834854284543f80da11d2a1ec291057550ee21b8536a87304dc08b543786621d4a9e9c47927a550d60d494338c761622a18c06d0a0550be197940ea85b4dc490a91e2a85717c4395542985160c1aa13c66b0c3d509616c86fea84711e424854218dbe13443a191a50a69507e0ff8310a83b0a44361541b900220dc4318493053e1bfa224c3a703ba3b2c2245419904222543a151938daa464aa0bc88f282b1d6439554138c521caaa08c089015d503e0ff9206a7ff11ec9ff540d828601e29f5c6eb27d5502e1c4842aa8071b7c26894030a6950261a98368a80f1bbc330874aa7430cb49d0523988fa1b7c8c9d1930a0a17c42fb9238a7ff4e3c8c98505111e4ffaa02c2f10e21500e41488270eb2462c39585ed0e7d50068c5850527ff17dc39f53fd86e6128a9fdc5a906e616829f5c5c927d54fe64108506a7d716842d286030cca498c9f581bea7ef16a426786faa7eb48a439653f38cca16829f8c0ff0642125c39693ef900a221a9f6c6eb0b921c3c38884cf05ea128c1b985a10b4a180c90893eb8322160a9f4c34f07154f9e9b8843926bb4d7444353e586be12441ed87ed10054e9636c93a509a6463c1b9881d279216829f1c47d09a64d429c3c50d270d4f86431881d0a094f7e314925aa7bb07940df53db8c524da29ecc48f20294e9e9d3888ea7af0c8439653d586c21f4402d53d389a6128a9e8c6370d961cca9e7c3af07621c3a9e6c8810df64f2e403886aa79320dc2d486fa8b0317642c053c78c720d9c8d753c590c2223a9e1c2d905714f0641086a4a71718dc9c5535186be4d429dfc087014d4ef63ac886ca7770f0439853b981de4ede09c8116a76b11642ac53b380520e329d8c18323994ebe0f885e4a75b16b437e53ab89a24aae9c792aaa753097412f820303854e9e92c8504a74b11f4269918f0946202c40e47b18f621d829d1c13f02114e861028310a73f008c0a9539d81da04229cdd09f212e1be484553998ec21ec413553978b5a4c3e315930ea6a34d448f1539583520ae29c9c88f24b2478a92ed25d23114e4690a872ca71f49643ac9050a71b1df43ab538b8d9646ba98bc6ed00e613cc38b93170e254e260fd861ea70f18f4399529f810e4a7a9c2c08701514e0e22783c908554e06374874aa6ff09d41398078a6fb133c38b537b8cd24a129bcc33126ef19a43a853758ae61244402883aa6e7144439953718c5a1caa9b7c6f123a94db62f085ad23114dae316935b26d348543955367a5520c129b2c0cd01594d8e3339284a6c31364299535f81ae06129aec75b0a654d6e23e9359878614129abc6670a3e1d2a398c71b03ea0c7c398535583de17929a9c3c50a0949d613e9274a6a312449a7c80110394d360148116a69703bc08b534989b21bea9a0c3c30a114c8e26284c3090a045a98bc6c70bc94c3e1af8572a5db135c37d52e783ea0c22971c1ef0bd14b5e374929d8cce1d2a946c0cb015910b6308842ca4eb09e403c525da23a1be48c05219869e0e3a90bc84b107d47de26986faa3c70f0c8c751d38cae48628e8c72723a1472638d91c8a383011c9a051b58ace4c5a406c5611019466e23392e2a3230f0c8e950518e3649d279dc04b24b9223601b91e28b03159c2c048818dc64a7243dc7252519) (ReplayFast.packedGroup 6 0x37eab1bc13f021958c62b3856900c601842f255779bc205ac70c556983860962a3bc0d32ad11e3e769878ea79f0b0412c4fa381a611b27c1c6b30d564f3a786c1e9035538de77c8f0d093e38da6fdc0e901024922507c5670ad2275e03a80730bc9272e1e2850893830eec34580d908e5250632386d5246124de36794768233010408c8f768ecb1d9427147db8c06182c12e459f8c7646ba2cec3af09fd15fe1a7836c823301147d18a0f023104763ed88168233046403a811a823304647d380451f46010c7c591ed1f6204742cf80451f4600a401380e7071e3dc42ce857f0d9e0db47d0848f1396270437c85711f260acc7c1457f8b3e010c7c595771f261be44e58941091e0a947d08f830afe0db22cec0451f46010c7c5859d0d4e1b248c686c72c623e847c1848f0ae2270208cc0451f46010c7c591ed1f62167c09d83af023213fc07386c9231a1c2c3638f711f423e4c1608f83054a15c449b459f80863e2c0228fa31bf637e44eb813b09720ebc08c802901e6167c1c749d793ae01147d18a0f89823eba4ebc0431f1601147d189d70b3e283a3c7c78f02fd283e6fc8dfb01e604724ebcfa700863e2c0228fa324323e84b1b91df23da3e0c2c38fb10ae227044eb84d3141d58de8f6963702721c5ab1bc11923da009c38b963583c6070ab19c59b0b3e1c3aa91c47d2a4558c60d582c103d6168a104c29704120c42b17c5a727ba1682b16c58903d646bab15c63906ca1622b14c6410445589e0a08104ac4b1ba4aef562381ae03641a2562181a203641ff51a589b21b548d28534ac3f03249df561d88fa142ab0dc32f24ed586634a833d0e2d585e8e680790bbe1c5ab0ac35f2b69584e3709230ac230f24228940aac1f1bcc99e560d8cb21734346560b8c5216b49e152ab89b24aaab04c65b2bbd581e31894c0ac0b21ac37f547da8fa4d6ab01d3f50e7d580623e95f6a37b07fc8de4697a5821a5634b86030d2957fe31984610d1922062b08880abfb0cbc96595fb8d6e507aafcc6c50e6957de395921526a557d640c9352abe71b6426b95f18e564ef437d55ef8de21d3aaf6c389299e578426685a725ca079401381beabd70dcc21b842aa79b19242b085b3279957a609c811aabcf201c43e55e5910a211c33c55e3865e524aaf0c3890de6130a9ecc5b90df547ce2b491f2a2b345649ec9180abbf0cbc3a655dd912220dc37d559bab3615d2aedc323240d5766acd86faabaf1bec9e5858eabab1ed443655d38c7e1ce2ae8d2310bf20c02245c7b7106e218c154848b0dfd573e37e95cd906e2162ae5c6f30b4157261ed84370d19571e2e395c58cb21a32ae1c4ef0ab1570632d9284ab7f1474a034769909a1da2aded50d246156ee28f9406ab73147c96b55b79072207aadac57307b61fbe3f7883a853f0a7c3b355b385121d9aad8c5c90e2956be9c89352ab5b110c33c55ab8c7a5302ad4c21d044609f404d53c39126224441c88370aea1bf40ce93c2ab4f1adc15c55a58c4a1cb2acbd5971125568e14891b1057204fc08355a1835218ec10e48319062215aa92d5251121567e2dc85752b361bf2acec5b90ae5566e418886ca9a320e4a6841a1844a08840d082010059566618f872cab2f211c33d55958c4a1caaac9c31d0e5946968d2873eab2318949eb558f8c820feaac6c4430a6551de31d947696a32d44ac5c327167d4cf6393933cab13177c4208078aa23035c2a78184822b009c01081152a2153d61c7838b23fa53d2079c0f301e21b0aac3c07f018e026ca9980a72abb0f24335955cab0b009ca1c5583891e560606e8100a917180c30883fe880b1794a4585ea87fb101430483fcaaff0fe41f2861eaafb0a5c1048316aaf704f408341b98b1a06e2abcc63b0b0555de09c81e305f147c61b683690c7247c22bcc799036e089c05343e98af20fa41b5539f804e4e7aabac62f0bcd55ce3678588a3f30ec42cd91f923e20e323c3c7e70f0d10ce247834d06c110b62168432aae319843a9556f8a624602ab6c0730a0155ae06c8474aad30fbc23a556781a611caab2c3e108e9558e087800d036d55861d88390aabf180c3088400aabb19049c4555b8fa21deaaacc6772311555e07792e4aaab541c08385030d9203b291fc625247d554e304861d04390fc6366873287c30f841f8861eaaa307540198041024a4a4aaa7c01f00f155364218768aa9715f41b6554981ea1b0aaa3c19503550ad60f5802701da0ad4aa2c57b0355550e0ef81beaa8315f42f5553f81d2041aa9ec70d05f154ee040809aaa7302340aa5537869e48642e4836caa6b1bc43a6553380fe031c05455318d321a848cfd231233e0c02a97c08301a6026aa96c1e7035548fe91f872aaa5749bca7a55298246545c070876f2a4f1e040885297807a4a5a707c031006a383aa92c8370df934f623e84791a79548e36c84d7094554862f69230aa3f471c432551d8ece21aaa8dc28d239154667538572a10f02dc05a9086aa2f01f40504f7b818602e47bd5515806200d40198fd89e0f0e947835513a77a1cbaa88d33b098d543e35b86c1098d48661d59218aa1b20dc448550b8312067aa84d1af278e4862a83c141021954160a284fb00e20612a81d1a103fe1abc18b550185320c5aa7fd2290e5d53f626880ff29f711e424954f9826e046aa7bc0c9015953d6331861ea9e7))) (q (q (ReplayFast.packedGroup 6 0xfa61dd83e888370ec420d554583d65512b66c1452da55b1e0f496c6aa8307acaa0553d83e254f2b62c3b72d895b260f296f4ad3b0ed4b6455c78a9e5b328dac60523695676311959ca10f1814b4e48818c9e22027bdc62f2b8d217e05c9086907b03147bd47a98242217a3b6c721107909ae05b826b0eda1ea2baac0c72ea95de609e953e823300fc08c457f875615fabbbc3b52c8555c63779570a86b1b3ca1a53e987564fa299bc3ad266d148e3038522a41f0644907520987564822bbac6ef2c5d505ea0b9612ae7f0a54b9f5773a7ea584abb8c27129795dbe95988890e5d5db63749286aed7053c284576983fe21ee197887aaecf4af418357658a125d8e2389230aec317b42f9919eaebf0ef42814ba5990233641928ba4a58707b4961575d83de17aa08ec127069a127c1b1811d09c91eee43087bb05a95d6e1d280c50ead5d661dc84feaeaf0eb420c8390adef0edcb7b575580fe54cc33580a6aea701040938ed2aea31b1c2c14255840e095499f574f819a10849c2574d89da1312ba5c66b085d553e23084692a9e0da2ba4c6130c3a10d2ba0c9c107125d02ba3c0d307de54eaba2c01f06d95d0e128861e8f5f180c309821c8f231ebc3c851cb83de472a046c08f011a187a20dc59508360e32ba0c68b25c55c1e0699706ae7f0a4c01655438322550ab9ec65d0792596e319861ea593596c15442d7851a0b5c9648300ae771bc4965541d8e4e5072b9cc293052a49bab9bc63307924c84b9ac24101964702b99c3c107b55cc63629386ae5f4f5c1449460ae5b1ab435a871290df1314376886f09855cae1d6838cae531c94334874b0d66187a12fc1e90435095e12f861304ad5c9e33386690cc22db2b92c5610c8a2122b91c51d0a3e2b0ab90c29123515c7e1979446ae3b221441c8576ae3718cc0f7868b252e0feab8cc6252b255c5e949881709cd0d461b496e506a210aab8ad6dd021d552607b9548ae27084430f571187c2026ab87c035073e4a4ab86c3af00f15c2e383870b01d95c26214953286ff0dfc3f3805aae0f0fac04d57058a82055c1978526ad07034cb4157038842033405457018a9605142814225877a5be210dc21b0c160892b7fc1132dfb1e1c1be56fb85360402b7cc1452d815bde2be85e6aa7b051ca9e56f58b36070a6fbcdf702fd5bce1db836cade30ec41c756ef8b3e06aab76c0cf2dd70fd404d56e9828e1c341de84feadcf033c04d56e5869e0eac1b456e3876a13eab5fc6f10a425afab70c39906f15b7e0f8807885d304940ee810f05d25b763e18784adb7182421a56d98ba618bc34756d780fe031c04d48f591f223d403c56d58cce1d42b69c3b90a9e1402b68c08111195ace07496b28027004c00d8078ad9f004400c8078856703b408342af85660abc36156cd8772035c236436b86a20daab65c861107e164ab64c3f506d15b1e15781aa810b07c42f340838106021430f56c58afa0daaaa5c3b72a955b0e118809e812b01ec1ec8094850318d414056c1806e033c03c47e1872e0d341bc83610fae1f82b5fc6670ea54d8e2909362849718bc96742418482092c30f56bd893e0442aa0c3b72a815aee2a08184ad7315ec16056b780865ad63b087c305c506ee3d081baad67050408351c580e24712b58c023014d5abe21493848f1f03043c751cb81b2472ab56c2450382008c0554f2980fa027a433c8671e52058c79756ab8d9a1b2c0d556758c7e59d2b49d69302de058c6e656a98c2e159c2b6969d013601bc06896a783560872b52c49f1c755a8e0439248aa5302d4a9456a19c9e14c4726569d8c2e5a72afac47b2be939f67058e7d1d860a9c704569f816a37cab4ec2232d1a0882b4dce01025a39bab40c12101ba043a96cc847103d30262b38569180a30242d98c069d1b5a0496c8e8caa170a9ca855699826204a470a5697818e5a5603f80a6ad2739240b08dd6ad233b0c0b78dd4ad1f00ec01b8222ad0f185c35f85670ada1aac110821d1bf65a1a175d2930df21f04175568d8ace15b4a96568b8282140ab44c0c5016e37cab43c2bb0355305609a80e7020d303e60a8c0e9c175a1c70582a11c055a1e15182a51cfd5a16066807f2d070fbc04d568183ae074473d4e81806a00cc740567f83123abab3ed67d02da058c6ff567d9c16057c724567b8176030c6ee567987ea0dba695cd2b1a5d383601880351c1959deb378dd702d6382ab37c16d2cdd597600c805d01350ac6158965caceb1aac8cc5673acb2041ab38d1fb038559be0b78dc89d7b573433d4e919d223af40e68ea89d23076c0e88e90ac830ebcb20566d9c2a14c4709566b828e0ebc28156699cda057c72656678d164eba6fece11093e37f2b32c84d0f960c1ab31c13d021959860888e4109c5597e074810a982b16ac60a476d8eda027ab2ec5670ada3c32b2dd1c30f655966010809a9cd315c4734565782460442b2ac045008238c2695c5670ad234ac2d68d28aca71acc35e85690ad613242638419071959467938f130df23b42b27c5ff0a1559362b3856d03d606aab25d34f09254dd6315835f26e95926778848f1e25591e0a7964588fa141a140c2810d25590e2b3856b06d946d6032806f01a603648da4825904a1d82b20c5690ad612c41c7563f9e263c242988e76ac7b0f9c1d9836aac7709ec0f8868eac730b2c7124dfb8072) (ReplayFast.packedGroup 6 0x529a9a3c7ed1072157c315980b268d495692a91e2a62725049899824b137171ca6755c98c560d7c1e1865b0c62478c40f88390fda4c3c2d495c8b0270d7cc095899a02645fc2479156b12f11c49825895836a164ac49c86331234964a4d588f90fa462c4a0588d88e24d4aae8c7c911225742a98c5fd2a61622e2899142aedf5dbc4325889a26a44ac2478ff8af33197cbcc588787621312c42c4c7098a120c1c65737ae6e4c62101c4c7098a1ae435e84850906013410152818e4a19a4940588381fe620688d9637202561fe84d901302d63d92a65cc01299631b2c3eca6b29962a12c3dd369260961e62e386908407080c30f58018c661144c005877958e148457458758dde4b1ac39c45130e30f241ff437187660dc267cc72b282618b467c538da71a0442bffc08d2ffd601ec038402ab671b6cad9586f8cc21682c36c6d92a3a47da9c4c63f2cea4e22427c84f2e6561ae21b842c905b211c4164819887220648f1521d8c4e48748f15869807a00ec2c4535184c6067492852d988f64d4290ed2d92439603623c980ca8ff11e4a3f58678db630b2c32c5610c9e0f1442654c58ac25312c31c4d330c347dcc29d8530921617e3dc8888b02721f493e97ef08f6220c40088850fda604ca705847851a611ac2ec71b30b711e4c08584788f2611ac2cc07508dd615e49b8cd4b0ab0d7cb99494781fe251ac29c5a930a30d648d7584f82965fe2c26c12b0925612e1e0884ca77718b432b93bab093195c42658478dce4722c22c6fb09125672c21c15f09256106025804d0b4d60fec1d89128f3f06dc3cf8782afeb1914bfa551b8db6546a245c6db0512122ac1ec6450b661b5c2c8583b8c761612c1cc031006a125ac1bc5b30dae1bf2c08c561302160d6076810a8407081c101802cb06710ecb99467186be157c1e1862710721fb4426930f0ce20f6ac17d82f10e560c607d8492b05f210c44047ef8fde5382bdcc55f2f7160b6248982b900a1a92c14c5610c9e2132c13c5ff060d60961af959cb04702040ad5821829e5fbac0fc66b085547de36c91f6b03b01d403985eab03710ec33c4831906219e2c0cd809302f1f2428585fb10c556a60d48369004a56a2be4c47b029e5f22c0ac14f16055f26c0497eeaf8b07ecbe497c5241e0872c09c165092d60463718862a44f08e491385909d7b188c2dc8ebd2f29519e3d38847047219ec0d69466b01f198437785a2b01b134c249580b83e621326e1c6671b856026390881d1046218c95985fd0611601e304861d0445370e1e48dc2ae870f24ba18dc2b00b00ec01b821ab0071374beb415d804a0572a3fc6d928fd0da6a1a8937076e0da2c00c3c908010576014815cafff55240ae54b38d9e52cabf2c35f2fc9532e36d94caaffb04fca9f57fb83fe0a4418b57f988f65fde1e2850aa43b192490e57bb836a5eeabfac5b30cf5370e22784309b73370c6d7cdaf0b5a36e2bf9c5b91b790fde58f8a8f036a29621f1c3e307ee187abf8c5610ecd5fbe23d97eaafdb03fc7fa559f8c46567abf5c3c30a155fa6041809aafcf56a40408222afcb188c2dc959d2fc720c433d57e18ece20cabefc6030c220feabeec3b506d95f6e31185b908f60d7c1e185732b6e142abecc6eb0b45494e0129252afaf016c3fd8446afab1b1c2e493eb0b06161c1d5834f0c720da2be9c6d909a61bfabe8c14102110e1e0268387005945f6269917ca2bf0ddc8af57cf8b563702403c80710a95f362d98dacaf9755240aa57c984425b5c12b57c788f6142abe2c2212dae52eabe1d62f0c220d5abe0c0ff18315efe1b4962dac5a17a48d757bda4c60702bddc6d70c8a16cc2c893cb0df95ee643697b78e3e11ec43057b58b06465c2c451918dce15841bb96cb0d4a0b4c40784a88c030f0c300884d2566207c8c853a7a48e11f49d357b38d9a4682a68c5b90c46565c4a082631126534410e57b184fe5ebe31a8692af5b07d414681b50f7f0b5411c87a70f7d4bee32c869125f64b1aad3c6a72b4d5eae1938a7ea6f714749bd57a98daa1b8462454418c5215d2231c3c32882504a22ec46308b95e9e31a97a583fe0872bd1d7932af959963909664af4307c42f555978c8e188c4a085b92b2d5e7e656814f1a715e76374874caf3716b4953579983f618d430f579787620e2abcac5b92efd54b632096292a5a0882bc9c023004e0552bc8c7390e765e3e30186a70e9933b6315862319d95e368d086a70c7e196c943827f0a7e1a4abc5c71d0caa07d4194884d0f96207c18486a30a15573eae7867aaf13008c0fe95a8a37b18fc8de57878b725e16195977f2a1a25029fad3f524614b8623392e0a55b1b940da92ad2f015e0eac992a9298d5e062d592a6aeff0b7436d86fcad971584b65556581a65592ac4c5dd2b1147e60f291f8aa5715a4a9554a78e4e529aa0bc625282d5dce3129772a95718e4a55577d8d5e507aaa7c03d2a9d5a1e3029686a79b1b8c9e6577b80da54fa08ec39b02395d061d69740ad8701f4b6156a98c0a5aa208ac0670229542631c9508aa6317d4a98531780ea4c5abbac6612ee9584e323961284bf07b412f56bd824e5af204ac0b90129542e0e5950aad5b032cb56563b8c6a58eaa88c13d2a2110ce1cd8432ab07049cac141b983a206e2a9bc3b72a6d4eb636b93acadef0ed427f56f583d65bdab69c42126c9)) (q (ReplayFast.packedGroup 6 0x61f2a30c1ff29a14b36a608d80a55f629c6c04e178cca572a5f9c6db32352cde1468bf3166e11ec0a798190ed936a60a78af69b430b74be94d818db62bdc9ff8b0c9aff48a4a0942a985ba03fc18d82a89afb1974b9b4d67b1824c1268dc6350d1d31b63e2830098d71964c624c6994020c8c584991516093176788946098a30d7caec4c3b8c8e5dca5c9c6cf30c128065008c69172631b4a248c6f0daa1bd462e847b322231ac323941f050e624a5c9cb9314023174c8e8bb501fe518c4418801301a3144b5f86f118764b2c6358d198c4a61ea5c9d90d140331a450094490db6507c8dd940f050e052c5c98d8118021c7c23d98ed0a2603fc70b92cd2996359c40e96bf2ff234625c9cc6914025124289941f0d6e4b2c14c86af281e46ec0ff86f524a60554040808f1726180c33386610442088c13c827d2a8e346cbdf807524f60be41a14d1b8c06346a5c9cc691402507c35b92cb2376052c35f940f245647d45c94cf98cd24aba5c9ccf9110621f441b927d29722e4a68dd55f08060ecc2394c038bf649f4be34b9397e635fcbca8d7c940331a439386f51b5208245c989ff140263ac60182dd0c7e07fca0f91bb32225df414c814b1b4a52ac5ca97bb1b4654ac68d8d8301fe0a2436d847b32425fe4436881d2efe5e5440085a91b42614424b54aba83e0a64360991103fe082439394f332454ae614882bf01d2568a5c9d8eb18d236a410487270dea644431f81ff283e46ecbbe82870d820a6439992b929e6144431f8733029607fc36d94ab17260674c7186db1122223c3db992117e60b74be2c0ff055553ce31f87332d1e59d4be2826f295646e40d280972afe0fd41f296ef0cca58b403183b129e54ae663486f53222507c14391bb3246052c36d8b9331c6223cc6799211af92e4e5c98d7f257264844475923a83e0a648dd81ff04125f14a96809702a9648692c847b0a1617ecbdb58eb98d263ac6d4588185de0bb4960807908ca1a4a6d4cc693102503c6d4591f8abe5184a09588385ba0a2419094e8b103620c289991d2286647cc40901305923054824591fb23e03fc600591f8db64ffac8ed40f18d1620e6348513281e2fcc16e9882b2374ae44a08b92b23303fc7ff5917828606126d4cda918060b74144946301fe0c84a75d4eb1105622e28184c8a5730caca764c69b1162a7439092b9322e31bc95d8c690dae317437b8bb5298246ccbc85917b116629e8e798a6b0c3134cc3058f784de63dac89c2dd2f75629e5828af708f62a7414686db0e42157c431881d2fc3053c28353898cd64e22be2c63f2f8954c6bf09824a5734ae454e8c5d322631ac0a794b910422254c7152b9b116473c54e828d25720c9c4a098cf111e191c36a8d7d2f6e17f40a78870a573644c54e86d51afe465e23d828d0e424ae2245c2dd064e0a3436a87212ba254c42454369a86a0da449b81a9232e009403781ef314d5f1613797c4b22b633c4a059138dea622cc88c631298209fc1a2834102860be4b1dc1e90f5e58eac85c1b50f921ef416a58ef912248c2b70c7df2dc1622e5428b0d31162a74c88990b051a1c8457b8b0908f61894395888310fa51bc93e98ef160d6446192828d32161c8493b8af725765cec23d8ae90a4a293c583827728de4c6440e935b1565643e36d84d32fa60b24252590bb21631b4c86cc5d232631bac85c6db064e36a46c198ad08f60a34390888310fa218c93e85fb3213053cbe359018ac2640241ad843106946463279190b20f18bc2e38ebab20b11449475903a6e248a49a247cf8f9e0c22c80c5b330d94b763b692dd254d63fe18f9846b1fb3aec12b81e5275163eea0a886cb18b18bcc6254178c8e505ac7cd1df04b163de0fd95a0b1eb053cb27d64f06114ae695c9893112217d443158f38c4a63c6395949b910621f4431927d293561162dc9844abb316e4aec959cb1df11ecab886610dde4fec9a99876b1db597c0858299062563ae903860b2981625e3299897246163a60f281c4b1cf06d4c1e58e58b66163ac71c6d52515638642d8471248d637e3239246b1bb053ca5c58db84fe4c62c49c71f0e7e2244c49888eb0db11e4c3658d98ad2178479358d79ff2597c837586388f2618ab73c0812dcd61863b387fd10d66182944c2772511635616c8700a33f0ca432a81f5233d4b3623c84d30ece4b3214ec5b90c461b544498891319e20e441b8575053a1bf2c69c65524a96346249934f0a09633e2dc855f0daa1c744498891107220dcc228862b19b187412e58cbb04a630c41958c98c621ce2c63c801308563162e3868eb187195c1e08848b183207cc24c3c5309162fe3a6874f0cce14928e3c27f06891bde23d80ff0516053c18d86f70a1617fc2fd91c7060d62f63098220b17703fcc5cc8831002124aa90d5210e550e1e1c398b786ca0d5ac5ac6530e7d4fdea6793f72bc162ce31a82208b2719342c9542ba4b21d64a1597c6b1630ca4a7657ed86425fb2c57d3fb11054d9e9b3872e8def0a2c40e8823104220043db92b309260aa418386f70bfa1a92c56c31f0e5d4fee36c84d308f2202c41b84a327f647da76dc47909a61b6476d8862aedf0c74bb758aba42a52e2c54c3c527495ab60f096acb14f026c10d58a5a26a44f437c910cb1471bc436158a1807600e415f589f87121bcc331962eb13b4e4c3a1580b8de6) (q (ReplayFast.packedGroup 6 0x644450084d917aa053c60195d5064a64542898157164a3944c2259158de246cc8ea8a3eb223206428e86f10db60a343a7982d86462f5243bc30316051ee6181863129822ffc18d82a90f661ee48e1887725e65dfc5c885a93059206618188191605575636d82dd0552575437f58198c9210fc33c48198db60a346018818a9570a3436d8c0290332064181981914022cb431894aab1db10dc9b054ab86061b6c146872129822f540a786f7064a648459d886d29563aeac0cc6db10320c0c146949d3209532e1928b3aa93b0c0c36d828d2f76490cc768baa903311ec18186db051a1c84a658a01293a144440c93d11a0e608478d93c0a93b532c50084d93032144c78d949cb033280436d8303051a18f4c0c58ed864a2f52c0cc4d908f61c840a79661164e547458c566188f6598440e850b0d9617ecc0c58cfa60a3482a65c47b06061b6c146872129960c94c6798ed1756371468386f71b063074c7b8db6b21b18dca60590588f61c8417d8157157e053cc108e57278163b618186db2f6663b48e798f58e421bdc60558ed88f60c0c36d828d0e42157c3b387b3055230646c18bd6b19f0c0c59686db08f60c0c14687210c7a1434a608f1b0ece1ecc1548a76a9971b6ca654c03829e11ec39098ad110621f46018862a52b13644418887106e1d6c9a492950a65629e9de9348b0f3504caf3979ab0a71b6c2d998e727974f2c9a456618c6e1b2c26c8801106e5982c25cb1f0b662c92c22c47b2f6e218c436881d26924c142d485b315a2533c58f581989b211ecbdb9764aa271b6c16e831d2a261bfabdcc6ff05ba3072a4ec3030db60a34bc4863929394bce14692f2a93b11ec18186db051a1c84bdb876710da1ff437d86ff092216a416e8359293a3072bcac72b26e2189468057899b8a36dcbdc93d8aecb1d9c43687fd2cc3614c9a455ad981653cc5eb481990324d24439886d108e5edc2af85ef0bea36c4ad68cfa903311ec26c85a92c9e36c467d85b3103236b4a678d1cac9f16e4a798d00aba33064605951d8abe54749ec55c18a3a5702180c1f5060156a637998a697f35ecc5fc43698dea06a449b94352b520da4bc485a92dca184c0fd86fd2c5e0b64ad3554783fa06faa97d19d24b2593aa90c4d71a6152be32e842ea95716a49a45425887e19fa76dc4430c4e19fa3e3c6470cf10c0e76d8303064e1b6c14687c71601465e32c98789db70c7cc0c4d3990da21ac3ac918b2a41343e21b853297ef1974a574bf5864e505a5ecc1272cc126ee220840c936f18b4c2548718cb25ec2245c4612f610c0e18183270db626ea181c327136e2504448883709160c0c8e791b310e126de36d89b7064e26ee14687c7829e1f1cbb249b789160c0c19386db051a26dc4dd8d351a7218c4a608bdf05ba0c6cc7a910d233e574489384df09c20ce419b8837212243dcbbf817d03b64e62245c3030916486c26c86db064e250444888370dfe0b7437d85b30b5222543ad8801051a64548cb8721308a2f6449b921b10021bd46c28d0f299e13e46ad9421301a05b476d4bd997ee2fd45ec863f0d96618ca678be689170c0c8d9921b09b20c9c36d828d31ea2f545fc848b17c31444c644bd5829e52aa245c4d904fe4c645ec927931da22440bc8837284a0d22181d1cf09162f54bd983271282224441b863f10e2053c18148719a6e5e545ef4303864e2504447919d0c8e21c418181f3063653445f04bd5a4865ecc193828d322a250444887b7239e1b6c15498ce891754bc56f92432f660c9c36d828d17aa0c6c245552fa4861cf437a82fb322209fca9781812a8e0cd2c7ac3270db60a3416e831b0dfe20dcae853898e464e22c76c653234954be31894c10e6a09fca9783492c765efcb55802303fa026c8dc54ab8e4211eca555393a72648c2c46d88d2ec15d9618485f90bfe5d92c75c3c52ed55f2631a952e97ab2f54be48bf8b19f2fd4be48bd0aa5f09fc10d87af2a5d63160fd821caa5f0874a9797b0b183135c2994897a566225c3e6882108fa48c42fb850aaf771184bdd57eb829e5faac53c389099961f632e9904b0a318d475d5845887e14cac16c6311d75606636d8bf2aec3194c91842a9851a0aa25f9c28d166f0c9cbb0872d166e2fcac0bc1fb04b52ce618d8b38b0135b5c12d57bf80de01b417c57bb8c664a22bbec5552eb2155abb9c20d042a187aaecc1691e8d551e0fd98050c6a197c9448ebb043a4cc4aa355cb8cf619e4bad86faaa8f07ac97042438692090c1a1553188c21a52a95c65f2f613686230855697fb358c6d08bfca9e7157c1af982ca947291ca678a52a7eb146ca51533b952a1596a678aa0851f15941478766870f4cec1e68387005947860ff91e0a5931bcc263521b94022a126c1c55f2a6131a641b855f18d12fcebb093f4966f21f42fc91c3243528065f98a01166e0cbc5874b3794020c8c36d8bf31b060cc4a7991b3153a0a3439086db14020c8c5278b3705ba03fc18d92c910c946ce36694c123661ceaa79caf714020c8c54e828d28ae2c326c1cccf1b06532e390828d08f6053ca55d809302e63d2966c0fb056d4abe0fa8c6c9b0318a46364c69b08a218a5f9cd810c7e36048e792cd255e532c500832d06462fcc44894ab18d1532e6c092af2f461cd4c6494c10a2207fc13f95032a5a0874ba395450d2952ae38e86a30d42) (ReplayFast.packedGroup 6 0x10041fe955f07965bccaff45fd88c21a4a2e3c325308d170e40e882310c64acc2fe830686d318cc346971b0d250aa60f582b6829b053423c847b10322b9a0a6c8190db61bd414682a9029a280427c84d91e220da22b1c4610abb196cbd8414d85521b6c14683690bfa15842f7872b110621f440091c31e3605342698f110a9620d473a414d8552053440c86db051a300c18f951b06464aec6ae43698e42218c62e42a990321bd4154856306d20aa42b0814d10321b6c78d855d0b86134c788853d280e575460845c38e422fbc37b8d628abb0aa40a68f1b06d215842af88190db61bd42ae84d31e2214f49bc94070b86171c0398147027607147678e3d05963aaa2e3d6f709fe0ef49c545c38e42301437b8d848abb0aa40a68f1b06d215742b0855f0e4a206436d82fb0b861b2c2e386ef280e60d42a081571c3a39d40af8e568b8f1c846ae86f717d5170e3908be90dee356a1b4c2a910321bd41b48563940213e426c8f1086d30aa42b0814d10321b6c1468f1b06d2134c788853d280e5ecc58f43698ac25ecc6b792bb06462f546b142a9829a206436d86f5051a1c8443188610ece207443687fd0552280427c84d926921bfc24882dd0eaa0da42b198dd17f9158e430886d269216a426c880910c620acbc485c70ac6196c3188d0f0d19158e2e1856286d30d642d486db051a1c843dc938b17d20da42d6857117d62e4c85d475590320aa450084d90dea13e48d9851322fd0aa614687210db6218443682a92fa60b743aa8a750e420a3436d814d10c22024c36886d2fa60b74422978914d921162d484d30ade53cc2d685c70ac6285c5e94755851a1c8436d82a910c261b40a688092f661d546038845162d301e390828d0db605344308809055261b426985a92f66171cc2547558b52134c2b794f30b5a171c67e8a170ea92fb60f383488553206457988190e420a3436d8863103a2fb43b387b30552299a5f6c6db051a1c843669387239e1cd455798211abe360c6ad4b93858261d250bc65b2bfd21de3669386908b18bc5c947b98db60a343908bef05ba1bfc4368f1110c11d566d799012a3a36aa2e3c6ef27fa61ba2e1c5b30b5a301a2b1cc052a3a30321b4cbed2a3a2fa20a6c8190606629c1b4866f06061b6c146872118a2171cc8f9513315a220c43e8801106e218ca3791c3051e60e424984910dfe1bec2fe856306b20e8c16f85a90b8621143aa862f235e1b3c4a4814c8eab285c0a6c31f01fa0c1c0a687548b8f31443dc836906061b6c14687211ada35c468388772baa53cc2b08c1d1b6e37042e389369ae30da418186db0c6253046b8855f239e63d46c54d7186d218c4a608c510f720c0c36d828d0e421d9c3d982a9239e56b26b6c819060635ecaea86312ba131461b4881906061b6c146872109a631446bd991f315a0c7c6b688832a3651bc1928d71320e2e1a628c3690606206426986db0e4218c4a608bf10dee359243bc36906061b6c39084d3051a1ee468394f31b6e18bc430986110da1b3cbdc47b98f721b6c1468c0310ed1ee63dc8c5110320c0c36d86f5051a527427c8f110e42218c40e98dd1b3d52761818369293a367a3dccc5106d2206436d86f5051a1c8492184f91e22218c40e98dd0f7131461b4881906061b6c14684d909a6486cbdd8b87064a2f546b2436990320c0cc53836887e318f41f843698db60a343908c5110c60da462ec883315931466288a0109b21bd440c84f91e2118de92c885086d3314450084d906061b6c146872110c221b437f82dd0c6e371460e951d1b6e0da431c86cf2ec918de6288a0109b21b6c390828d10c620ac62e986d06065984b27958d0d9618dcbb2558d99f656346d85661851a1c8436d87670ffa21844368c5d18a2280431e96610d96618ab30c4d90db621b44048303051a1c84bca951d2cc2362abcac86d10120c0c36d828d1b325986c878bd498bb314450084d90dea206427c83030db60a343908d752cc235ec62e98acacc31c8426c951d1ada59846b2576589b22184bb256618c6e1c840a79660af131b2c31b9860906b0c7c41a43699b6e0da460e54ab808a01042534c5190320c0c36d828d0e42629c628872929565e5428b88831e36218aa55c6db06062064c538721051a647ca558d651b16134cc5695d50c72220c5ff86cf27a3200441b986298a30c0c40c86db051a1c849e88c511b3e35ec269814f0dee5e24c908c1d10da0da2628c81906061b6cc828d651b3233dc2698c512baa362cc868bfeb20b0c0c36d828d32095746a608bf0a7a30c0c59683031032629c36d828d0e42143431e93d107e23c6c3b387b305522fc426995d0b14f11ec23c8d64b05b60b4a095869864a2952c22c63730d1568613f9435035256843d7885d04025c1cbd8573386be5ccac16c5ad314d50c60389430909f0f04427573388725cca9aec6231ca316e49ec95cd30310da631d8368903320643788e5126ba570450084d925960cc4aea984532222c029aece51103260b450084d9322a2bf49ae984516014d7619896bf16022b14c56843f26b94aa695492f2b22b60b450084d92baa3944c88d1b314d160b672888190de21474a1b9285280e180cc22982d1601611618f98ad10fa470c9798a4cb05b530457e8a4d15f6644c5344e5190321bc436d828d1ca260b49654e5190321b6c146872105f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fdc63f942d31b62aea97dc6c9159d366e9c893049b2b11ec1af84968b8b18d43d7869287bb0f0c23d862b06be1c742af964f23c64b6440f881d10721fb44268801261e0f741ed864d092e075c1d380bf025a17123f7c35f0fde52d263fcc7f25f61b24b6f8b8d1b2a0cac6324d9598fe1b246cd8c650d9231fc6ca941725f55b7e63f86c91b2a366c97d96df282e3192b6fd6df28ca3312b6fc32718c9523e2d58b1c9b3731fc36486cd1b3549162688d769aa3188c1af924526e131fe97d86c927ee523c6a893ff0dc231faa47d48f25f61b249fb853b282621f48c597a92515523e9fb92fb0d9214ec323938f111e1d141918629246a052c9ff86e10d5e0c4ca478c28abdb1b7c9ff55cb8656505aa47cb2317ea2a32a15c14b2ff5509e3238744a5f750ac9fb92fb0d921a9c5918acf284e4d5c5858aff0d922b8423d8a570cce14ec314871b0abe1ab4353872b110a220c421948f065e2a94546828d2f02218c58e86e715e21484af6548f8a7618a43648ae10e5621f493e8883100211ecb5f8af129721344c2193aaa8571b2457f86c927ee4bec353942b23aa295aa15c6c915c214ec3149193282607d443e8aa524fa613cbfd5427968a4bea9fbc6c90d9a2ca29d2c0d908dd49169229832a5f71b2459551938e36157cc2488852825361e33c8359086e509a638c53b18bb11ec31495f6870b0e14b17453b8d921b3c29d8b1497e71b845f9453b8a761b3c56d4b458d4e4752528c331259514ee29d8b448bfb077426c8533074e5ad229dd6df18ba17f490d86550daa2944918888f0eb21cac31286210be61cbc44a875b1122200444987a709b234e437f934927fe31c463981dd0b521b3c3538d8725f64b1c21b81ad0a7608e411d812f018200fc3b183a302da1262528cc5d0656317436a96df27fe523a2fed8090d9e29442fe887d2316317436a86550e7d414635693f68bfb317436a96df18e21b3c82885fd315a4ffc66045fdadbe1b3ca0797fb0646052c320872b0bda1894918888f285617f46c35051a6e24ffc6794cb78296464a62ecc712b96501c62e95cb0d9e32dca178cc0996f3174828921b2b96147463886612dbe1b3c9d2942f196d4e9635393a527f617c4441872a98bb414490d95cb0a3e147463886612dbe1b3c3538c5d159262a45754c5d8d4e356c9fd8c5ca0a31b3cbc4976508f61364b6f92ab20a2220c43e88012f2b49f4249815f29714146b6f84d9255611ec3979051103a20040b68492af1350bcae556e18cc657b2ae5c6cf163117f632c827f0bf9464ebf7921526e106be32886d70ac211ec38d86250b665c6cbb0872b247e4e2c02181af09ba221444182291086211cc24884d100220dc2c78679078e60e4b7095ca98e700c401a849898e35b7c63886d527fe1b3c62f8c71168a195436a9193064648c444988430d9e36140da98e71b0e1b3cb6f8c71168a195436a9193064648c4447875926e218d4449884318e6089c6c297a319e64a9c0e381ff04fe08842d4869507de43b2638c6cf18e22c62b63d8ab0e55464ea078c7398e25b7c3678c732f125b1c8c98dacad8f1b5c9ff96c6af130534a47c6cf18bd31ce66a9193198131c636786a718e21d34197979498e3184c6388749240e5ee2638c6cf0d92196c2f0948f18e631c42d99188aecb33040a68c5ead6b14d4299812f01865ad23a9c32f240e184c3a94b57a77a4dc25a2c6cf2f125d945ce86cf168a0534b8f8b56aecb60d4bc486cf2eca1a9cc25c6690e9960d6367978928ca0cc4b635789af126026a3297b98d9e5e5654f814d150d5e26b6f86cf0daa4ffc5c45765a8ca5b1a638cc71029a2a82bb1c4b509f15d8636b86250b6657c2639ccd1029a31cab8dc625307a579c395485baec6216ab6fc6cd0d9e2c5aa92c6d52a4a638ab63cc77029a33525b9c6490c962dcab61cd451aa216b46a54db38b6616ac6d956b780ea01cc2f28716acff0ec49d945818d8e1602412c5d30d29160632d86e90b01171641285c4acc30a74c71564fa3c656dca5a564b885658ee1d7838eabab09fcc595369a73207640ed86fca56b18b434d936926b1160631785d32db24cbc2c0868d256a1c42ae8c3bb2dbd56b61e193a6ab1b14cc1b9986aaac7174ca8dc27f0d2921fe21f86250a6621fc39555138daa1cfaa79c35f2009530698280ff08f6592aa4ec28910c1509e28983faa7fb1d149c7888ea7cf07840cb823d037d4e2e31298fb23ed491e8fb950d248d4a160e5967e8f3b1e043ce9562a42f046c08b86ed01e546ce3628732a35b04f4082519785320c6285dc77902013b3e987835f0fdd3aae1e4845107f539d690b92a69caf1c7c9ad847d278138f626b93e69c3b0814a134daf858653126c1c47d26a535c62d48d6fa8823a9ca094d6db01208826b1c6330bf9357e1e1884c88ff11fc007427b84f658ea6aec56731b1343eb91987699fb02dcb61411580be0452628c62f232d304636f97608b271b742c94c078c6661ca0cac1952d8d301601996b685530bb41544c038b5216b42d08dc097fb09bcc624bef8b5216b42d08dba97d718cc3474be9a35a027a5eac5ad1b612f4ec238a4a97270a34c8592f2940314749424845af662f3a41ac33104ee0d02415c6a7250d20663a787510d4e180c8cc480988f6526c39685ef0be2218c40e918e8f731bbcc37475588c2) (ReplayFast.packedGroup 6 0x1b342fe8b2c947730cc90d86290e5622144418839100220dca2093490e06067434d82d9259a124a3f4c09129151cc61e286570e61129e753930e88c7504c29d418798fe14ec2dc85fd094e17f429d8c7f030e28ec3f48cbf19c6118c29d8c7f0bfa061c51d87e9197e338ca16814b2ff6053c6594cbf8b5a33fc6a7862930264dc251dc53b18fe16b42fe8d9318fe17f451d8cbf1992347e0a68c66997f1fa435385a9258e17f435794652a8627dc31a91d097df05346214a3b8bfa34fa253cd531b32129c69093050a764f6c0c344a798fe14ec2dc85fd0d4e16b46dd866317de0dcc2d494cf1aea1b646a984d3030e366423d871b2826647c441880b106e129cbe982c519051fa629d81870c521c6c63f85ad0b7216a42fe855f0d4e28ec3f48b1b1aa636646d29413110a220c43e880b24fa4c146928d2117de533c1b995231ae91fa663f87e9147614ec2d685a90bfa1aac3538cbf1a7e364c0a68659258e3324a32954304fe554c8fa4cbf8a76061c63f85ad0b5217f43538cbf1a9e350c32c85a106e6504c441887d101649f4a918d33299e34341e2850902965fecc758cb2997f31fc29d81870c5216b42d485fd0d5630cc23d814d0e56220c43e880124fa124498283591ec2347c6528659197d3d8631986ab0d521974228973d180e083c34847e98a7631fc2d685fd18fa17f463385a90a76061c31485fd189a1cac43e927d260a1fa46214d7b8f4e488a51dc5a9147657fc63f853b0b7217f45934d258cc619946908ba72ff24bec0a597fb19b532febfd93f723e9300e35586a90c3e083c1ff4a3b830e14ec63f85ad0bfa364c6a793db14764c1468f4a3b8a7631fc2d685fd0b72636c6dd4a379906053466d48718db24f4a3f8d09702de3d823f5ccbf029a316a3f4c63308a257120c3cc7f0bfa1b346ac81871866486c29d85b91b8a16b46e086590b52367c3f48d25260a4b6493e8ce3104e18ccc76868c8fd3533cc3e8d7b27c6341a0c3c6cd18fe14ec2dc85fd1b8a16b46e088710bfa1b3463f853b0b7237142308d0708ae34946ac862b086e1a9c2d485ad1b824b1c32c8a39147a18d4c28868f03c24b84c2a811f0d9a17f45d5865707821a9c63f853b0b7237142d485ad1b824b1c60183731ab228dc51d85bd0b760a6c3f587e90fba1fc4a5a840f013a1d843cb819f030e06fa601c5ad0b7237146e08659180533de9de872c99c72ab46718c7f1526053453d4ce38d9a338c35385fd1a0e1984aef8d0699c75fec2fe8ce319ee052c671853b27b617f4a5c8cee99c7338c197986ab0db1ab435385212dc1339e25385a906e61ee2671cce70a761abc197941310fa49f4671814b0625338e283850908fa0f1467296bf19c561ae29d862918fe1a9c330941311064fec5578ab12d7e61ec555586186522962c0dc4d328470d7c9b893ef2845575e2d695d6af1361b429d56f5a8020b8a753cea726e154968c59270a947505c656547f8b72606aa00c5bd03aa51026cbd27d280135fe9828471316930ce26c921a971f0c0c61945fd971e17f4a3f8d7f111e4964a1594b89aff35fcc308c7f0daa1b3439f8655309d2e3e6bf98610d9a2a9a2fecd7f30c21b342fe8cc71b2e51945c74d978d9a31fc6bf85fd31c62c922fecd7f30c21b34663947f18fe17f490d86cf0d925fec0ff86352f1209fc0c197792f4e08840d18081013611846b186950c2219642f396f5077a45642a083fa971f35fc3668b8f112635fc63f853b0d9a195442388391b2e188c2dc95250cf615d416c8263033a0adc10d97fb03fe528a6bfc53b30d635fc95055ff8cb257fac35c53b30d661b64419412b0d714ec6bf883728fe31fc36a98610bfa486c353873f0c86194c32a986b27f631fcc36905115325194525586d952a5194523586b9542519452950518a364142c30cc7f06061b345478c7f060651fc36a93ff150560d61818a8aaf570c0c547547f8a7631fc36a983528fe0c7cbd558438eb2504aa3fd47f152d5eae986887d23165eac3a158358d9a31fca3f8cb10606312aa3fd47f30671b3457154a3aef65b42a3fcc7f0daa14eca09887d23161cfc32a947ea6771b54c71950d27b117f663f86d5267617f429d8891111e22543ac875b282660d22fed33b306631fc36a86cd0e7e17b432a984f0bfa1caa99dd83318fe1b54366984325421cfc3a192710bda194cc27933b152e51fea328a48a67713643958883101620dc9a486ff0b520b24a3f94a328ca4cec54c54a3a946292ac27caa728ca2962c21cc7f0daa14ec36686a71122223c41b92590eb2610c26c934927b216a42d69413164a2c7c32c93fb0b422bcc1c48ad1260a2c02c21d41315c560ce63f86d5060660cc448888f112a1d643ad853b306a18a4acc5835906e31fc29d86cd05362b8c47588ef09b24d2437f85bb0b7a5ad2c19cc7f06061b345478c7f0daa0c0c39f85ed2b3217f663f829b110e1d6c44188370daa29fc45788b309b24d242fe86feb013053c92554fb89a253ea9a3c3c30ca64c149a3881eaf73055ca9d81ff04415e2636786c90d5a1aac35486a70c6a09fcc028349055e0bb417785c50f5e4b84233868f3082179abb2c5170aa12d6e5a4832716b55b7e068953aa7ef052c1df97c698ff31fc3648afe909f0d7c4274c7f8d922b8463f8c7127ed4bee0fa984898ff1b2457092fb0d92)) (q (ReplayFast.packedGroup 6 0x2a3a0cfc37f030e31fc353819f25961fac3d58b41029a0cbc5a947ab830e1a9c943837f18fe14ec36693630f56504c4f4887d0db649f44fc8b4293d35704619921b0cb64d8ca098cbf1106221c94a88370eb618cc9a485330a1e16a421b917f0d2a12c494687b922ca3eac2058b6c833f067c1bf818718fe1a9c4f48b8318aa49945aac14d197127a60c386a726c647543d58b6f13d22e2a5a2ca9b1477053454145fd8bfa3162513cc81029a33620cfc19f0f570dfc0c38c7f0d9a1a9c8ea8b4b029a5c7c5ae45fd829a32f20cfc19f0a7631fc1bf85b90c461eac51385fd2435289e1bf818718fe1a9c8ea8b81168614740a6875316a91eae0cf81870f561a9c9ab91d516d51eae63f853b0b7228ec1bf419f8a76188c63f85b92826221441c8575108e1c6c2af829b144e19241e2923f0cf221340e984410f56067a513c1870d4e31fc1bf8a2724364d5c29d9413110611ec5a2874b0a3a47545b44b45906e1c6c3349727167a5314b8d82c32759289e29d837f2826220c3b48c7e93f34c1459e49e998e20dfa4d8c043250925a61ae85bb0ae5212632d928e8ed3136423d880128264aacbca887c86ff1da41bf8ade8ed32b5c3b4853b30661e5c0c38c7f0d4e29449438a7f15b218a438d855f282622144248ad50a422b0454b92fb14912126441883710161b6c26b847d25221bfc162949a8e630c7c636437f8e620dfcc198c7f0a7616e431481870d4e57cc4b4884915a925a6c198c7f0e6214ec2dc86292826221442398191581212629094368e631da456c437fb06631fc3b4853b0c521c6c3cb855f0d9a1cc41bf8d351956342c5bc81f50c96212467494130786497a424c3c90c9616e43149413110a20e442386411b0e56721bfc53b18fe1e5cc1987690e6216e4314818706fe326caf99363194d0dfe29d8c7f0f2e60cc3b487310b7218a44b49413110a220c41c8843108e20dcace8703109219e42218b6119c633ac3f0837e92d31b3429d8c7f0f2e60cc3b487310b7218a438d855f0c82144ca0988851072211cace8359109219e421b83fb077e0f2442681f516cd21263258a488e6316e431487310bfb17f4c0c47f98c82601a398c6290abe34d4655873116f11da60c386a726ae2b0456b81870ff2570435391d50a7660cc314871b0f2e31fc2af83c5152e292456a8a7f03ea195c36c847d051a1da23fcc6a7030e4d5c8ea853b306618a463f86cf0d9221245bd8b670b722ddc3fc851d2c022dd2424c8490d4e061c9ab8ac0909314ecc1986290f2e157c54b873115ad1fe6a0392b68fd72d140c347c18db20ddc32795d68f2f5c7c0c345fdb086215a0c3c5fd030e2b92381c6d925d91aa6324947e89871c6c6b3438d87620e321bfc6d70ca2163a0c6c6352ee1061e2fe8c030a76504c3548c7f031a1b6c67f8c7f031a1b6c34d84c318d214ec3148187110a20e42b9835d288200cc441883723ee21f493e88010d5217f436786c90d4e1e5c2fb86430c921374424921b18661c0c3f594010ff225a41bf87c092d3463c6c9437f8712533c2d381e50bd611341de916f22c211141bf48498f8217f469087f98c9217f462147c18bfa316a3cbcc7f110a211c0c3853b0c521f0433d8679018a20e4a2081d3031a1b6c34d857306ba00cc441883710fa49f4400871b0bfa157c14d84dd13f21d843cb819f10920f144d8419f83a6062e0c5819e8f8331fc0c686db0d36061c44188371002221442388390bfa14ec14d84dd12d218a433d8679018a51040e9857306ba00cc2538ed30ff2111c26c87c10e05137626e984d0e0526c62fe8c668fd717f44b447c18c5219ec33c80c52882074c3e08572831b130c634853b0c52061c44288390ae60d74a20803318fe220c41b91f7108e21f4253871b0bfa0a6c37d86fd269230cc26e84892802647c0c68b730fd648fc33c80c5180a111c4d887f913d23b4a3e0d70f0f825bd24d8c44713621fe49fa8a271da5301637d84dd24fa2e1c4fcd30513f12e1e33c80c500663aba4d8c44713623b2a3f5cb730986220c41b87eb1a852dce63f8883106e061c37d8c33098647dc43e927d0d5217f46ba8dbb20a230123f5cc7f029a061c37d8c3323ee17f43258b731b3e41443f59465170d367e550946517452dce3248b7328ca32926a1c6a9030e130c63f8883106e1bec6198c6923ee17f467f86491886316c690d3f518f933fe2fe8c82980b633c6cc44c38d5217f42618645164d130e38d853b18fe220c41b8187110a20e431486d70ae61bec244991f09ba133c65f921b275a0d748fb887d24fa211c42186a90bfa1ab435385910b1e0b0c1b98c050cf235d42618d990a36633a602cc7f0dae061c44288430b22220c41b853b10724eb4a0094410bfa0a6c60280c5247e320a634c53b0c52061c44288390ae60d74a208883106e211c42184a70e361aa42fe8c7f053634046718cff0dae191492793ad0df631a433d86790586072c26e80c5180932fe36b982c8d5332fc35481870bfa14eca09888510724c3c55f4c038d9a2cb2354c1870bfa14ec3668d211b3e18a46a185fd0d9a34846cf86a90c3a184c319818718fe14ec1ac8a3b08c2300c3494da58c52350ea8c94129a4b144c8c24d219a4a636c6904d258d9a17f429d8c5d165934862fe8ad28d5317f435586a92e7a2b4c29d8cbf0c5217f4c3d8b02997f) (q (ReplayFast.packedGroup 6 0x159c2b483bb275e1a2c6d1c22f1d7d31be2b4856d03e2070c7564b958d7e15a46d18b9518de06d474b8325283e333a7d7cd050c2e181417883372c9a087247fc1f10d66159c2b486ab275e23fc7d751939a0a0bc4b26870d0c2e1814b1f833d0439463e49191b52c2d34162b485670bc207c46a1860d2f6133be61a8cef1a0a053464c4f619ec205ac0b08dfea2c707bc43d50518c2e181413f821c9f5f183430286929c3f592470f4cf799ee1bf27d4c1e503813d869818e009d331acc35587129cf70764060826c897315a42b584b9071d39a673d85711d3139767348e5c9dbb5f3c6db4eaf8ace15a47574ecb8dc61642759c64b0c8a2e8a757cc0b0b56304a753ced91dba1c6c2978e65018604c4396971711061274c084e519c0e123c7594da78ace15a4038806f0bc936962b4856b0719367e2b48d9f0b7216ac6df4d9f8ace15a4be68db49b2319dc75f4d8d8b5a35726c3c5690ace178435986ab069235fe38983bd26a935e607796a29aeb0ef42f24d67877211ca6acd7c11aa5350e1dd887a9a6b307407f8d589a43037cc50933c9a2f14743a74d138b662c82688c6d51afd342e1dc92e10a0533fe1dc92c499eb189492d4593a54249342c94ceba4362c2a674d09b22fe14c48b94ce78e164802671cca31ec90d461db835099af1b546198d972c0932fe61986fe996b53ac3964cab8bba177c03c4ca3a13605ac0b090132a7e41f264ec6032db532368b88fa90816458a63fc37722c931c68bb916908163eba636c05f00c65db42814c698cba013402383c925353186329951298ab16ac5504c438cc21bbcc204c3d875e0ee421542adb0be0ab2611c1e3037d3016024804d0999087e137821e9807127c8254b93813618d40414b87809a5c325c1c6db0dce2bc25c0d7bf067d2de6546832b14ad2dde07f901496eb0fb430f4b73829646ea5b7c3c510a2243c3664b698792113c2174491866212423b4c6510ed12d56a5f93d696a70c84b014a3b864e611a105c0a7277e082a44bc47d112e54bc184888f0bf248c2513c47d2fed285e1d6838e82b30cc40ac46cd8dc61b324fcc6e5172527a623d886292e70c6c0a794288f8b1f1418349698d3e1a6435091c890f715a42b385e68fd7549443e4797864e584a2d1c5a70b460d54bcb4769864a4bcc0da92e9047112460fd84908ea707c417c46cfa4fa462c28485070bee1a6c91846cd8c9e487a364c10b2cbe540229dc65b10f5130e31693d6892319a49584463aff60a44a5997fd27290dfe040802c86f75064284435b9866369c2688d78835f037c01d80390579067e06f82913142583a0c3ca99029a2a0206fc53b18fe067c1bf86d908f2134c0c3871f035e18a4a09991f110a220c43e88391002202c41b927d12d2124424986ff0df64c141ad80df025616b40e2c4a325220dec1628787021d06be3668a8f18fe0dfc366814d0f2e2a9a0c3c1af18fe0dfc0cf81870cc21a9cc57846303890a3e36c86ff0df60b1467341af98fe0dfc0cf853b0d9a0a6c147921b098606bc6c844c3851e31fc1bf921b0a761b3465f8b00851f0a3c0c386cd0d4e130c36493571a2d1b2663f819f0db20dfc269853b0b5a1becc21886c89874d5c688428f98fe0dfc0cf84d308f21b640c3853b053607140d7921b0f82508c147880b106e128c37d93d906e616a43dc8753142e3632147d789038b1b3458041af88f21b64269871b0c52504cc8f88851106221c41c8801101620dc3ad896918e652ac25291f72fa616f416296b4833f1b3c63f853b06fe06bc90d81c52826220c41b8c33033e1b6c9ec814d110a1fb465f8629051e061c35386c90ea65ccc9b184c28ea7338c67a46c98d9e31fc29d837f035e486c0e29413110620dc619819f0db64f640c38afd0db618cc32d92948987344cb048c9c833f130c3678c230d9e14ec63f837f035e486c0e29413110e1d6c65f8c33051e067c11381870d4e14cc364843f2c122a2a367c53b18fe0dfc0d7921b038a504c3b48882898714ec63f837f035e486c0e2941311061da426146c998c261b461c44c398fe28ec1bf41c598fe0dfc36687ab0d9a2a3c63f837f030e1b3435381c509861fac51344dd8db616b49e5979a8987061c36686a72c122c920e2cc7f0db60dfc0d78c332436067c0c3853b0c46614c728942f051e067c11381870d9a328cc368cd6835f0a3c0cf822706fe061c63f853b0d9e1b2436686a72b8214743a9874b280e180c30985e1035e289c54785b9029a2a840da90f123f607120d7c187051e1474a0386a726ae1d4cae0819f06fe31fc29d8629098613740a681f512e606bc8c98c3c92e70dfc63f828f030e1a9c28e87531689137629d8c7f06fe067c14781872b821a9c28e8753280e130c55081af30f2308a261ca8b029a61e4550428f89861a9c0c39609051d130e147853b13d218a40cf837f030e31fc2af86cf0d921a9c2618a81029a1b6c32d921b186613e4a098cbf11062a8441b93490b521ee494a857f0c6645541af8c8c851f0dfc63f8797051e2d5462a428f98fe0dfc29d89e9033e0a6c1478cb5029a313a147c64b0b7211eca098da5247e2214441887d06ba099441c8847100220dca2084dd150216e491f86290e361b6c0a6828f12e62e1a4f4c6cd18fe0dfc3cb85fc89874d5c54c814d03ea30dc2618c4e8fd7582455387ab829a) (ReplayFast.packedGroup 6 0x6121bfc56d0ad600dc1bf424583c209149304a2990da1bea4d9c62b2b6925ae12493be89731afc35582bb2d19072e2d685ab164501f6023804b04c1004e0e58ed10972004c16385690ada01f462a41358cf648f4ad2407d80260c8c0e581351e4e183430b85670ad201f412c8277089a17822d7c2d31c5912e62d78013064615a42b684b9038e368c5a644b98396004c19186b30c1a185c30286ab04b201f4388868f0971004e00989b317461acc35581cb0e221c4c1de896b0ace185c3028569069205145d38a290bc92e9e30686050d26035cac44ba39366004c30686170c0a12e434786931a8628a60f5821c9367004c2d7c1cb0b5e09fc22645af84fe12e62b48c7d0ace31dc6c68c86889b1acc2b385690d5635fc38842db8ad215b40f081c284d7361c731413583961acc30286ab0b523aec3888bd480fb15a42b681e50385004e4d98a2900263b540e586bf0d5604d4717807d182a0aea03ec07d14ed04d603e81cb1d861afc2b385690ada1aac02082cb024a3a540e181c704a647748ef81c903ca37bc75882b91dc202dc4a28c0b1d5e16bc9cc407d83963b0c2b4856d05360b6c09a8e950386071c12991dd23be01cc0f28def1d6239f4770807d020a392203ec56700fa09ac2d58b18826b072c76182dd0536159c2b682cb1c5e113408b8073026a06ac705444d8536072c76186b30ace15b435580e71c1659340d58ee100ee163476b84b90e2a2caa009c01313661afcb3a844d27422cee4918c1d063e2f32491c32106363382226cbab06422cea009ca291366072c35f86ab0572248c00941af9c5238ec2c68e30802715a435581cb0d7e0ae48ef819d057606bc30686170c0a15b42b5967503462e8c1109687062e2e9c12d8d6d00fe031c054802d0206004c2268b2d0c1a159c302831f19aa304c66d8d710d21304e2b38cd50b5635ba5d3cbab063e2d7a5d1d6750ace15a4131826f04fe2e745d58ba7174618a47598c12924715a48ef860d0c2e011c491826f04b5361eb1c8e5e98275f8ca204a298ad22c824d9c5690ada089c0e38ead1b0e26cc0da8569044e28a40e586170d7e1814355919906920c5c6e0961f18263ac41188dee9827072c35f85690d560c8460982b903465a1a6c3c9b3044e072c35986170d7e15a43558dbb145206d4728833b062e3a0c7408dbf0e2209fc6c34e839d86398c0b696911bf63822740c5690d7e185c18b81cb0d560b2c16e8c13287a30546fd8e2f1c4a05bc6e54dbb8ad215b462a49b39b7615a42b68227038e26cc7564e518d7e507a6ddc5691b76159c0da8dad03ea0a3430286ab233228c46e04dbb8ad215b41138c55838e3ab2518c6290e6126ce55081b516bd072e0e58f270396183430b8605146231544d982d90c2e1afc2b48263066e0c4413f8dbb1906336c6cfc6e50ca20c94bd64c55936639440a381cb0c1a1afc30286ab18aa07b46cf82f131422f543468ebb050a0ee449180789b3f07b4728814705f2367c1378ba69b3f181472881cb0c1a1a3475d828510820ee449191cc98ab18140e5860d0c2e28c62b3856d0d1e2f5417a82f12d4d26ce6cf82f11d5e15b42b382f503561aac30291991462185c35f856913660cdc1888ee3063a315466a4da39d5a368c7754ba38ace15a45d18ba70b562e72728c1cb0d661aac3878e811ca136fe6df8c87036a2ea26b6c60d0c2e18141378d6c9d03072c302860d25a939465ea8f269b6f36dc7354bd59b3e159c2b48b2317aa36ea701ce0307520e9c7804e039e0e3c3a6e2c5670ad658f26dbce5f0b1a39ca5cacb951e4d36c6314971d282536962b4856d2c69341677685711d0531be743848f1c052e56756858d1df928a64b58a29036a248a518c5670ad23b72507cf271de215c474749eb9ca23ae20e5c1cb1a0a0bc4b2689b38c2e181410e41cb936658c46d381f1141e4a5c68282f12c9a3a042b38569275e3e0c1dd8395172a1c3437a856d038616a430b86bf0c0a1aac19b833d062246644f581cb1d2e3a5413782cd144a0c845d5832519c12896a658bcc859b32245dd831d1859072e355860523321afc30b83110ace15a402182cd18ee31f46448bbb185a188c145831d1cfe3b5c0e58ea6859b1aac30291990ace15a45128dad1b6e06c431282cc944b188c3558605233228940d882cc944b1afc30b83110ad237046098aa1063a3b54137832517450b3602186ab0c0a466432281b50dca2894166858f1de63bd47418e6b107e04c4061875927ae4a12512c26f17550b360da86bf0c2e0c44166826f16be0c7459d42cd80863b541668ea693d71aac30291990ace15a46dd8a311b62320c60c945d1b8a336c18e86291d2a3b5c0d88ea6936734143868605144a31bc4d982f7050a56224d9c6b30c1a185435e85690092011c0268a29085e13244d992a513d5289668285dd172a1c342b4856d03e2070c30686050d26484c6d28faf144a15a4024896b1452248cb2981b513d63a84714849f1d35289668282f11f5e17745ca860d0c0a1a4c23485690ada07c40e191ff239a259c5128921139e06d44a38e049f5f2e5430686051a0a1a4c234861726620bdcac44b959f5e18345ca86170ad215b40f881c3256131be2b385690776599a5cacd050e1a15a42b681f10386159c7d782f105ee2e548c983bb275e31bc8c791b51dd5463e490918ea36b)))) (q (q (ReplayFast.packedGroup 6 0x594462b80e71c6d09ae16d826b0af238fc1658eac8af30b6c19d85ae835f1acc35e81af0991138e1b7856718de123c6198e1b1bfa15c46b5441d883a379a225c1b90162350c223c00f1ced06e66f3800f037210742a785491ce1107605f8f088373379c05f86b30d7a06e426484c70a36361478441b99bce003c0dc841d0896138c2238e250a9a38d2271ce6f0a9a3c2a225c36f06b2185430284030a9a39da223c52f017a02cc007805300ae0dbc2b38569085237ac7308e6b13c209141a6849f1b6e0df46788d690fbe0d7c40884e28853153478e441d9bce02fc0078e6d1e06150478241b99bce02cc05f85690ad6285c1c98df308523c120d7c3ad2ca5062609e818482a304f4b5d40e7827a151c0c2400f80ae0dbc05d80b5088e003cb3d8dc713c209146f28dd302a2376c1a6858d01ce372c0dc8dcd01c206240d7837d0f0e595a0d7c1511bb6126c24f8de31bbe150c1dc814109f5062600780bb01ce372c02b967b016a371c22382451ba627846f281511bb616340c4836f069a011c05886bf0ad21aac6e481af093e377c1dc92c30972375415e8dd1054a0b2c5db41b9ae9e378a0d7d6fd0f51039e05d800f088e59ec4f08de5016a371c1228dd302a2376c2c68189008e35e4073418986de159c2b4803b0312280a073c00f0176111c05a8dc7048a374cb3d89e11bca05446ed858d0c2e1afc2b48dcd1bae0c5c55082fd01cd06262b88dd081cf376412496d31bc5003e22380c3001e3a0402382451db23a7c073818904263a146fd950b1c250626061800f1db2058c72640e78186003c22382131d0a3a041228e9f031201fc02a80b10f26039c7198579035e0b2c77383371d8d039e01b837f01cd06be02a80b105a615e2007c0b5001e37e20a8c41d1b09003e00797472e9e3c5a027c36f06b234142c68e68801f011c01b807f2492111c12289e10426013c05886bf08960544055822710d231546c28cd501b60dbc2b48e231c4e38a471881af03120d340dc8aa1001e1e6a6c2c5690ad65caa66ac07f006e039e073967c98ab111c4f08f2682a3111c4f082130842107462a400f86de00d42b38569031215c400781511b093156223824506de159c2b48ea51d163be479085710b1a2c424f0c3bb1b7d112e223807f008e00dc924821301b65a0c225496b869a0de2225c447048a014c02a80b11d123a8c0c4844b0156089c1248ee905a61e7e3cf810e8897108478b444781823afa1b7cef12eee3bc42b3856b2de60dbc4f0844706de25ac0e8844b13c233546d28e0502d6374a4b5c44b19aa386c0b68ee08ff7032c4b54447888e084c6d28e9088970dbc4f082b1088f3694746436f93c23bc478e8cd50ace15ac223836f2cf204fc7278dde86df111c7788f1d0ace15ac70a836f07ea3abc6ef4447888e3bc42b3856b08960dbc7788f1d1b8a335429883f502d63772225ccd5088e14c44f08ef11e3a37142b3856b2cda59e409f8eb102c23772223cef10ace15ac71d8ef11e3a371466a8d8f1e3a3bc46e28e0313c231546c384471b7a335409882d91c8e368c7048de700b61fec0b0844b1c225ff4725444b9b8a112c09f953f1cb1112e2038e131bfe112c20586771bd24a7c7034da39b463bc2723cf1d1de2159c2b58eaf2cf2379a223cdbd19aa04c416c8ef11b8a159c2b5964306de01d41fa967b1c12016c3fd84471bba05840b58eb09c1300c4019802f1d3637226decda51d0d363e0588e812cf601fcb754c559b1e31546f24d8f9de2368c78e49e19de23c742b3856b1c1236f44f096791bc927867788f1d1c1236f435986ab0e2a33547418dc51c06159c2b5836f0afe0f541fa8ddb1bbe37746ea80450df214c40618b0b0a1a278460a8dc9006259bc6c749e19bb601146ef86b30d7a13246e5849f13c25c5a704c6170c0a15a42b68e0903ba0744b388e929c1307242b4856d1d9a073c0e18ea89b7b36f462accd51de205ac0b08e1b18aa39526deccd51de236f40b581611c1231547234dbd9d4e335435986ab0e2a3a0c7788f1d1b8a380c7578dbd1c2a590c03a8e4faa7e05847274dbd99aa02ec0178ef10ace1be40b0816f0afe2c2c6e285670ad6590c1b7807507aa14347588d8f008a595460a8e109b1f159c2b4805b09d21fec22584470ce63b0c6c7987b1b793b0e6d985ab1b363622758ce132a7e3932757c16b19a93a9e66a8ef11e3a3714753816b2cd9361e6c38ef09d4f33547788f1d1b8a590c03a953f02c25a82750c1f1252d3a6e6e882b11ba93a5e72981631dbd039e02480e69d0f01140218e9a9d0704c40978ec89d03030cb4f4e519e1e5a9477d45af9d2616bc7624c0f8ace15b4606d44b035530262b48c09181e072c2dc8c0c9c9303845ec4e3b87aa0dba717c5411e4536466c88f26981f15a46078c089c5b1acc306833b0e99382e3028617044137be5ca89da9b7f159c2b48dbe9b83153c6a14dbf8d164d526ddcf0b093e38d224bc479092d368e2b3856b2cf136367938d911e11361e2b3857e9aff18342b386050ad217848b1869299ab33547914d71826e53621bfc04901de0dfa6b6c0d71a8705140c24cd59de239dcb21807100ea5aec78e4c7d819e061262ac0e92c8601d40834c138d661af4605c049009a13225eac04729212eae1f7851881cf039c9244ba787de59d428a4a178ad215ac50b4ba38192) (ReplayFast.packedGroup 6 0xe401e806b2b8224cc27f89d301fe1d0626990008c031c7c30045778cc21bbca03851d071658ba246c05513360d7c4e7429f8a1a4c1a135cb57131101562bb91a300aa1e5c49f863f2d1e07fc4be831b053e15dc8d180550c7e5a3c0ff897d065206e450688411646188c30981f3300a098c3cb893f0caa123443286d30dba1f2ca338a1e80ab15dc02a863f17b901563cb826b17ea0152135c6d510820a7c4bd8943127501562bb81b90daa1e5c14f874100aa09ac49a89438636123202ac069108201ac2bb81b90dea17ac36a829f0caa00e431185b92b2e19ecae7832910b2249c3ee80550ae91e5ebd985778e8200e401d857717aa25844bf830325de28ca2bbc74112861d042bb8a33108228ac14f803b007a256c508863b12ba16122bbc955007200ec2bb87971fbd15de3a0884105d22844515862317ea255414f8655006e00ec4b086e124e21234449897f1072211c4a685770cfe3d241ec89988f2f303c4aa829f0e8200ec1518797066e258419590b6981f2fd44aa803b215525564aa8bf584c660124acc16520b925564aa8741007200ec9788741108228ac4aa82e91422188c01c803d12b221543f28571200a0a9c89549558e8228cc3a0884114560a7c5fa8a1112aa565a5fac8410e8228ac14f803b007a18eca1a8585128625762d4978512c1256e3a0978712c125663a0829f2a4a25824aac32b12c123f6033806911f723ec17c879691f700e401d82a105463f7a3cbc039007642c41538fee891b0a2c8cf429f853e080c3a097b312390a7e3a08203123a23ec14f89170c62123410188fb0072242c07f8ff8853f080c14f890a891b080c18d968f03fe240214fc20311f6080c3a0891d0372244c31186470cde00e401b803b00d201ac10d8263234624642f5829f0daa16e4ae780558542015214fc2030e8224740dc89130c4619bc2af871d007200ec01e806900d624642f586d50b72567c2ba8fdd217220cc246829e8e831e5c4ad82030e8224045fa88fc8e831d043cbc94d0f2d254e2d4923e929b00dc01d81ff2c511e5e3cb8c0f12b20c8c1958953129a46ec65b895492b325644ad8c6f129a2574c47937098df505c4ad49598f2e2f5466a8c6f12b6189401d959524da505c43e895912a6462cbea923312ae1a6c1af93f099ab256ca0b894c981f256c1018c0e8f2f256c1018741120624049b8887d23161e5a3a0c95b0e82572c4a5474192b6189418f874098df256ca0b892498ab03fcc0647978f2e23f2607c8fd17c71b8492b495b9082256c4e24bdd83fe5a3a4adc95b108318d44204bd5807200ec06f91b0976f0a2425c49f1a45256524adc9f127fe1b844ad493981fe24e25abc0ff1251285e01c82b6937f1b1c4df47c79126211c3e349eb81be50124dfc03b007a18e42c4486981fe24ea3f2c6470cf50ba601d803d05d11f864df8957029a25da3cdc6470c4a580a3c9c25d2422095a3c3c9350b7224ea38ac037007a3da48ad83d922f116be22195e48af316cc50144e3854e0a9467b44b98abe218a225c4d70db21bfa223c47d2b5d10a629e874a883b053c45b42e98d8e50ca16dc03900764bba158cf2f1f9e05847df426b92ee06e44bf424586625afa10ecb5723ed080e13798048377189493641b98d9661120d7c04b008e1874308826081cf08c41344093aa0e037c1594055854a3fda029d50d2fa5003e3159614801b111c00784290019013e16582e8801b111c0588d4300a6013c0078447001a1acc35f86ab035e285c7858ef71b76015410989e105721c5478c966309c634aa02ac447009e02c43028617043a1afc35581890576303a029d675001e2eac006404f888e003c21480b1322d003e223800d009e024c02980550d7a185c35f800f01f20ce4188815681270dbc1ac86150c0a0fecb6b8f03017237d2029c0532cea145a029c04f088e00341b783590d66183435e86bf0d56014c10982bd012614342a58541098e1d2c0098e7d1c3e2f7c5ee923917c5024eb3a851280af0c0c5df4053809e111c006803701621af435f8053008e01fc00780f92cea54cc05385130d66183430a86050ad215ac2a58541040610ac1c780772d0d013e22386bf0d56013cb3182b9001a111c027805701620084b3a86050c2a0dbc1ac809b07f61acc30685670ad21aac10985130a9615046b187130bc259445918d911e09015e09e86bf0d56003c084805304260ae2027c447001a013c0078055867a014eb448ded01723ada027c2b1088e0034058861700420cf4446400f806e15b42b58bd4801b379c05e81b9089610740d78a17001a3ad471580bd1d72127c0078e610162062405e80b31bda02c41b783591c0e27ac0b280931c8a1f842039384801b107422581af142e379c059800f01620dbc1ac85670ad22784027800d05b60cf47128deb1cde39cc72f8db71cd60b4c24f8e671ad2092472e93bf05623d82006c04f1bce02cc007800d048a0cf46f5400d809e10744f0844b035e285c007805300ae01541b780e7067a39bc72f8db71cd60d3424f837d2dfe1f9400681ba81cf013c007833d1c49013e20e89e1089606bc50b800f01620b6c135804f0d661aac38a84b91cc5013e16d86b313c21aac38a81af142e039cb2885670ad231d463c8c57009e394225cc5691cde39cc6db86f918f1039e25c86b313c21aac38a81af142e)) (q (ReplayFast.packedGroup 6 0x1ad4387972d03e250321ebc01103024b02049c14101250ba636c84d727b10b6e1e0864908190ae6119823121bd0a7e7c78f89045e3e6a116c44326b649f441398c0840709bca5d8257241e1eba0e0cff902d63d520dcc0df057104461d0836081572c3c5428327153901ae06f8295057d01a6093811080cf110c21d8c9e80ab18fc10d8221007b064c0d5403b802201e496181ef0e2100e631785d32ea100de1649680802b4e44be340118022005414380df3141005600a8741007218a402a8203006e248498881f50e6100de01e801101be628435b80370076601419b874d00cb180c3098222802b00543a09413007100560dc894b015625f436d8203120201544c1803d05b201a400a81bf0e8200e4314855f0e3622144418839108620dc431979b1542603c2d485730e0212244b7403d802200ec50b40398372004401e8039286a25da01cc01100aa080c0338065007200dc00a803b007a01a403581c1286a2864c0281bf12ae0adc42e8263064a0b6417897a1140e603c3258577140507060088203007a50d448941b997aa0042055c2db0021005e1eb8fb08023005c24688ab0372080c01c803b0ed208b495d82e9038202ac008891d12062454312829f12321b5c80b84e32181070601d803d0b0e5e3c2c2401185d200540348203091a08b495d81c107ae0042174c48d045a4aec420806900d60ba42f243d7a28e08dc87840ab891a08b495d8769002e21041eb80ab053e287c2d58a0c853f08b4246829f1082100a055c9910b56263a008c2030022019414f80ab115600e401d8f811ede0a9c7cb422d8406229445588b10512123419783230ed206e447688ab0c4a08b445b440380ca00dc01e806b29265e7430186112916100c29f8472845b0c749574017853e08b442089a9081e110c4d0848d002e15c414f8841091a005c174c03b007a01a403582e90c7617a42c24571853e08b44d288411352019403583d508de01a42f289a30b561c52207cbf5045a0a7c0dc89ab1156103c42b87590985103e116829f0406241c42089a90c9606e44d5862d0cfd08b61018841045a245c21d86490372247431683c100ca01ac14f83d508de12344558015007601a42b884c3110a1fdc423840d0cf20dcc2d4840f0f72070448a858d214115c601e9150881f080c01d803d0b5215c4c1f422d8ed206e447686270e361cac21d86270cae0f04032806b10820a7c1ea846f091a004410180ab002a01a4442887d0fee211c33f86790b5208b42078df106e6630c3dc822903823e1a116c43b0c4e080c00a8069045a08c4c6181bf1d391d2e30e83fe891b01544558841145e0a7c4d789cf037228e4312806700ca00e401d806900d612343a58a350fc2266c4df8a1913ee251c23d93f10ae23f7a3f0c1b900aa28e46a882e914291d2e02a803b007a16a42dc983b142912360dc80551472080c490864b17ea48fa14fc05504061d2c490848d130607d40dc8a3911560c741458841145e189414f9592891b2fd402a874b091a25344cd448d80aa21043a58a2f0406248432588ab00ce0194034806b091a28d40ff968f12ce18ec75e8a18891b0f540dc80551472019c032803d00d201ac19082e91432123489547978c4a1e1e19297828ed32104470474b908223843a088ab0e961da431283232f061c6c1979363129625c44ba82890dce11f4c784769840622923a5c6672d7e1d04bce88ab0e36210447088b1119223445c1828908fa63ca3a0c1b911d915de37297ac860f10fc1bb915c802f080c00a801700d615da14fc87d23864c5418341b9a3461d040dc803900761d2c15b893f28920a7c493474baf66019c03482f88e83019c01d80690536468c3a0874b216a0a9417c910c8e97468c14d88fc8e83468c14d8067007201a447d8ff88af312c427d441d83ea1da21ebc74b0af10a7e496814d124908d636c8e56837306e402a91a3146a08d44ff8067007201ac4e7850309b2251c80641b980aa468c51a823503722854032806900d6581cad585eb08ea28bc4cd85b90e2909ae0da86cc846b468c0dc8235141a0154034806700ca01ac0dc8a1928921f8211ac1b9040601a40358235123209ac2f5829f2486240a14fc20304d6245c488890b0b72188c01c803d2fb63b3c1af8165200509ae10180551242244414f89032b92242a11ac235007200f44e497b3127e03fc92194f3132d08d602a82352486273c42082350abe512431f97b3125a5a3c4e28989137233b44b7828b063610740f9864b0786599211ac235108201540dc8039006e00f4034806b0bd628bc2dc826b091a400c7ad8171225109ae02a80392b5614344a39010846b5ecc0dc826b06be08d4ae48796846b0d7c31583d50406019401c80370022005401e806900d617ac3a093630a3a02ac237940703821d2c98790031dde3d6c7cf914f21c620cc434893907ae08d4b92474b8b7216b450d474180d201ac2f5835f00ce00e401e84ff0e9616e4434874113b91d2e1af92d284d706e4033806900d621942f5874b09fe09ac3c38929125e14348be474b8de214743a588bb0c22180c01b803d0a1a100a135c06900d606e443285eb007209ac4ee898b0b7203fc286901084d701ac03384ff00d206e443285eb09a6490c01c899304d616e48054865853e5704494898d1316512438f86d90dee25b23cbc9b900ce) (q (ReplayFast.packedGroup 6 0x5fe42f997668ee3053c3b8490581f60b6415d48fd8c621a3246dc7230cb218c430f48d78c621a4a2ccc59923bd20b6299882d0cf1228638f8d5e86af0f2c1ab489f805e00cc01a80311fb63cac1fa8fd8913b0cbc985489b865e51e4b124833a9fa11e4c1547ef8dda13b499745938dd21c4a24bc5d3126d12561d9846e85a30a644ad40398fde23ac473899905a2236c01c849714261b1c24a8eff13cd12564b285930dca15844e684790929164e14489371289125638d803500621d9c3d987fd10664df424a449791b600d41b787252b72476c37488d70d8e1c3c38884cf09ea13b4178944d0722164c4638031092e2674484895106ee06d47f144978dc61c6c2b08035006211e424a87fd0ece125c4a782891255125e0188377200d00e601c88d7092e23ca419c03300620b6417882ab1289125e2ec86c70b52236c322803506de56e48ed8497106624144cf899d132e200c42192a7129d20ce8ed871b1066520446388af1146233c45486e306ee06d423e82892d9520ce2d484cf118e230c1bb84791019164e07697d0892f1ba4adc87250b2500e601c849711ae174c46f459389da1474c429325242d125e46b86e90d8e1c3c38884f705ea237c30d862f0cb620cc34640399426228401c8a2c85ff1b1c27686ed0e1e1c4c2ec85db05ee0bfc026859312a90bfe37684ed26450b4646d899911ce0b4446b82ff0dba227492b8039134d0bfe473899911ae230c24b88db0c9a1b7438d8561113627bc23d89970ffa49f48c58767297248c4143814b05fe0c8c18989789137236c36e928b1122223c40087590c4a24c22c9c96f2769125e2e9824a85a3266416889ed133626f216dc71b08f64f0498242d191b6239c4d2934505a225444488801092d0b4646d88e7134a0ddc32686dd268a224c421858f0b5222443fb859313421b1c0178031127e226c46f82db05a2261c44f8639278e54248d78f5d200e0fac47e915d0cee43f44b8890885a3202c23c82d130b9226e47388db06ee193436e93451126210c2c785a90c5e3aec44d803885a30b44254493f865624fa4d2c9a1136a1b749ff89d09347098c1a449a189da1bb499788df13e24a821ebc62f0a36115c96792130baa0f5cae1895c9337265c9a79304892f00d4018849693331fbc4cc88ea9263265c01a803127ae125c4e894a51261266601980351b612656230951a8fdf468c3f7924313291fbe8d189f5239e282c01780330fde271a24cc035006230cc24c499788f660e201cc27f0072174c0d2869512c2260c17b87168023004467f48ff802223fa4c9c0111a1526460088caa931f00445c345818022160234bc0110d2d26360088bf6870f00441c3498b802262024c4c01130151176008845c93070044970497f80225ce24bec0112e7d25ee00891ca92ef0044b0b49758022529a4b8c01126fd25be00893b092db004493a496b80224ca24b3c0111c712586008919a92bb0044960495b802249ba1e6c0110799255e008924892ab00448f4402d802200b203cc01100f1253639381568343195442d415d81be0cec19c894d2352241c15b86b7052a51ec388814503d6177431a815d2d9e054a0aec01100ba033c0ae81a0929b03a44a68154927f06d449f494d8676020431a80e92a7208821e9cb5b06560ca4614408f811e0f4a4a5d77f2b6621aa4a3c725314524fe366924d182124eeb559198821f049408749398a5e335a404c71b101124d60b690f692671c7c4f445778aee550a050c145014124be1488d20912f1b7c44b492d806626c2494c62b30a91aa631186a8924f191c923485b8dbe216a492c71f25f50b6e21d82da92431c9c70e491d826e061248cc1372d75168e30885a2922f18ac76747ef8c561fba48ac32513f1244e1cb896a92230a440dc490b8de2345a3f0c3310fc1241e06f943c9207037ca0e42bf81be0afa15dc0df05751b4606f86d09203037caa248fd827e050438b48fb84fe5e9a476c0df2c15238606f93c291a319acba148c98e365cba3aac6330ea922ee38f949a916f00acbe148b1ac8647c2455c6f32dc1229632489ba90d31c6c4db486581be4ae237bc71f0ded210638f98488ce31c7c338483388ce553a3fac0df2b451f860fd8cf88fb300441de81ef25b51e3e0ec878e8f63037cb5c4771863e4d9a399c7eb26e119fe023804d0cfe10b429388f9008e013433f87690e6622f4469877111e24ad43d8477180be01343b847b1a46e4a8439f88dd0c861bccc2047338cfe013402383c9085e198c3b488f900c6017c026804911a6237446286dd27fe1ccc47847718092018c399d1b30e661a9c356988a8ed3180c304842e81cf07343d880e68e831a9c35684c88e2b0c0c45c4701826204bc37f467f8a5201340238c71118117968f195b7261d161eaca922931bd15aec3e931908a218cc1e4865d0ad615a41b796f106b210bc603962104e25a522c2c01130fa4c640f784510cba0f24990842b2e6e032c1d891e90d561af4359887b09e64c942634577a3be1734c28457182825a2c2b885738dda13ea2b8c1412aa90af606f82bc89c7138c6198b0b09a22bc2271cad915aa135c570448d80224732244c417015a02a4239846d0112197cb2d437980225742050d27b0a01002e3b887d90142002c1bc4363869a0e5c1b1440f8db219241bb85b30b1e1fd420644038022) (ReplayFast.packedGroup 6 0x31c03c485f816a3e9241ec85f107a3e3209ac625026930fea8c930c986b04947dc4bf582522fd212dc207267e096a612c0b71ef930462f48c4300f1303e1f596c4875701341d5807897ef00fc7ba4bf5825a048480d4bdd824604c47db42eb87520baa5eac6331d552e1e01a93d49707127c4ed4b6f828a5b8a2fcc2ed0bf12db6392852696d3181430a83fe96b719ac19a41d196b607440ed81cd21a107465ad90c303a243ca5adc1cf03ba076486342a785460a9c856498f931e0ef49f94b57875a1682171c1e1037d00de09082c9006e5b74171493988f624e2433ca7b065629123a2c47b0e890ac6158816f10cd0b4619693a1124208241684a398ac216cc4a542b19e860ac2003c231000d25664ac8f4c8beb17d4c494a35836a5c6a519c43f0c920f1420692a32b2928be2f083b1241258b2516c6b70d5e1c442ec85db00f128ae178834292df147cb6a496192de119c2348961091a0a0c1a34a2589da4b7a1e6c3cd23e9287e0a180d706f1286e0fd863b8ace18ec30f4a19876e15fc1b68b69004a029a50bd47524e1285607494f08023011c0084a13824a037415181008afb1854306842e88df0fd4a9d436b81b21a2c1dd846e848f0644123804b076e15f4bb983cd06d528460a284fa941b550c0f2892a94172a2c16e8b22940f11ec9ba4a03b1be52a4a7d4897829e225a0e1c199038527fe0af901493f3053c55149f7b02a2aa24fad04b05a643ba4f6c53120ed271e14589c693d3277484049e78a4e1494333979c93bb36a454e49d3a116445c298911293a31f3441098ea939f0f24331842e939b0ca4ac549c9904e14d217fc51b05fd271e1448c24938b0a243709892937f0dcc9f54371a2560dc4898478f825e1e3a4dec6e131a526ee32386df272526e632586490c8a2db222cc43b1251114e22c845300f126deab79176936b0bc4ad382b7012651ea130c1c304c126c654589af86562952033c06729a6332a033c067192210fc64549aba0ba41dc33b908293531bb4c43870e80fb182c301807c934f29741958a3e934b267c53c49a1864e296a4cfc329064a2a424cec14f31c10b5637082d4933707d4c144999829e1d124cbc5f10a11161628283c31525094612884170c3d15ae2c2856b1af9261e8599109054a3fc24bcc933103925de0c1818112ee264427a854f0d2d25de0c1818112ee2644233961892df11a4233848d0e2e1a2c1a34917836a2dba182c1f506520c1224ec6d9244a20dca62858f093a1bea41dc6513129004ebd98013289229da401c7dd106e15d437e819d05b206e2009d1cf00251ece16e86db0dfd004e8d18012855706fc0f181e50e21004ea2480131a92004ca2487b319f636d463b82dd0512362c31f81ff2a06052cbf380ff2fde067440e87b705551ecea2480131b6a31dc36d82891b161c7c31f81ff0e46490c6a48c3308f6530407f8d1d092647cc3fe97f11b59004ea248b2b03fe512400987b3100625e464148038f660674a2486230b7215d441d8805189a5124633847b01fe3654249898718691ecea248c670c7e07fc47d92510446320c131826f0122313431185b9169a11ec07f89170c9630d49218c33092619ec42388028027157c14d944912de1c7c3d9819d11f6004c6a98d5908f656cc3fe8d95092634044c3d2431865004e00986af2341004e92882630c7e07fc111944900261c8c18b97e70e7255fc3218ebc8f671b6c16e959f28921ecc4c388fb1aa5261e0ff94491aa625e639a98c904fe540c8dc97472f46240434a47b392de1c7c16e82890abe11ecad987b32f8925bea248b0292cb01d4a1f42bd83d607c415e495f8ed21a4a4a8c64d0c8e52221a9c3b706a60db24a7ca25064e0cac598493183f6551a495c1b9052606fa46dc0d30422020cb88488b81925aba417c12709ce20b672080688893030c37f86fb0e0211223cfc649087e20b22fac5f70bea4f823cec57f29151d169fc83dc8d9f0f743a187451042535a004c63b2ea1001e0e6879d0ede027c00380090f3d17e61a081e7037117b6102832d04b90f7644a83dd0e85105637585c90d8e1c421eec895284e53541ee86e115150f7644a87450bda10541ee88950ca61d0c41786df0bf117b61ee889524d620bc63d441587ba1052184c28d029e0c2220ac89529ba17b21eed5d307ba468c36743dd912a5374a138b230d9e236c1ee926b0a5e34bc6a686f3111607ec20a488b87ba2254a6e8b7d0caa5ea491846cf912a537436785ed910e1d1441785ed0e563212367c895284e221c367888b11b649e43a285ed0e5617e464048db912a536a445c895105d1b3e44a882f112a1d1444385ed0e5622549358c7a87bb14bc1ee85128bf331644458c4087bb11ec44a87430e8a17dc282881d100260e436f882f24f2236c367942729ba57e41ee94dd12550f761ee814f0bf1236e44a9427105e2a2a367c8db112a537449886cf0ffa11eca6e942724f21d0c3a2882f0dbe17b4c1c96c707ba30ac2fccc272bf230a21eec6550bf214bc3938513129e081454595f90c6230fc62b895f23e6626c61883dd18e9253e5a395f9169124c644a926b0a5e24c43a28647163657e42894931912a24ae935882f18f1236e44a87cd299222543a244158c62466406f856911b619648e7827f2f62554c34791b907760f7c1608fa3082a169a484c3c5002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc2a581eb1b950ff65fb84f50a5e37343888c591bfa45dc36383fd06da07246dd4b6f999a0c6c60049b98772153cab343fd98e25f5c1e8c0b9018a3e42003cdff000d02b61e88b6f0802501c9bc84f91b1e0ff405680a70cce37649c143fd87fa0f445b784f90a1a15242009407099e370c1c88e268e8f1a9c3a743fd87a22dbcc3f81452d9a0ff21e8c66f16de26e420087471ba2501c9bc83d12daa36ce19781571b5126e6200940716de4de43a3929d0d66199c39283cf1b1e36ca1e8c6672d9a0f3c06480a7004a0f44b25474796de1d1c3378e1d080209249bc940713720e44267826322ee31c46e48aab159e3854bf291a10d962b22713d4071c4b31c470a4e238a9606123a3c401280e2dbc33784f91b1e361c7118e251ba21d1a712d77d30b2155a711c40116de13e433794071b0e5b347034e1d87724e92124c24926ee4a32128c251238138565688acf2ec22b2a0e0c1c1212137461dc85491ba138160d385828e8f1d1c6da412ba23642f480990ed025634126bec1d5039e42925b7c40125ae524c197866f270238145b7815705611e5e45a88f1114e1e5c4564b6f8c22180c70a91c516de35f270ac54b0a9e557a709c16f02da3cda708c54908d53816200949326863812704c12902463ee2703c54b1b9536c66d88a7c9c0b468c28b844da0fa404c0b28f6488031134b5984009bff410c87382cb222535ee4be82be889b1004226808102ae338e0aa80f5065e507a3a3cdd302d63732226c44d0a8a14f4c3f444d89f210040ab84010e8e0204226853d0a861ba43928d7b0e16338c6af97ca99c735ec3868ce29af7100422685430a7a1d1c6bd80810dd2357c3928dff1c071c24be54dff8dd25c7c3884d7b8e8e1ba42008725120e338c384808102aa5aa4aa44ce3880211342a1853d0e8e54ec0688dca8e8f11342a2853d09ee338a23ac2970059113620086e9268662fa200c4750802150c29e844d1af61d1c3928d5f012536ee00f89669af71004226853d08ea35ec6dd43fdadee0ff26ddc66f2576361c0a084ff021a0ed4a4f8dd49af71c94374979d1acf18340494c83a576320a226cdc708031c9433784f9238a10041dc8d6709f6284433381471af60d24226820f2ac935ee20083b909f6050427c8a112346144c6bd440189f2468c37484012dd236ec19b98be9bc7057c0b6906e8803541423a944f080213e4392866f1bfe1134320820f1bc60d0a6ffd505069137f6090812b2065100627c91a308ea149428983c9080136ee2898dca857336d44d582b902be36ea4abc0472b0e01fc4ab4df982ca059c7aa4df39f8e05c479f4df18c8208826f6d04d205619dc8214c258cee451a41ec83d1849001e87f90e72226410c7d280b7024a001a6f5c2d3059644426f4d03d20520b1c8194de5842660ea6efc2f1037136fe151911088eb11d429e8dde88eb13e46df84749bc71d2430f44758a4a13e4374866f238a11d46f1872501525b5c6a680931b51378e2a295049bbf15146ed4dddacba25b2124c2492519376e84d913902c641f201dc0d100753766012963a9baf058c0af8ff69bab2c448c34dd39e9a3da433b8f5e8a03018c02f85009b9b37347f34dd192ca14026e6d0170cee40226e5d173220619dc8c34dc9958210ec5564dc78a7a15146d44475877211d26e2c66f0ad2159c6ba8d8c9b7f468c28c4dbd819600ea6ddcfe70cee405a6dbd6691c2535ee6bd909a9b53404c84d815f20f90ae64d58db502be402214fc2b9053e36a487c4db5a3ce42226d9d1c1014e1824012964a9b2304946c8474b8c161d2a6d8cad115822b0cc238a949abf5ddc6d54d5982da41b2054cd5901523d4c0b090688153058c6af4089811202a26d6c041208136ae302861507f536a611b90c492af1afc35e89569b4b1b6436d86d718a5368eaa9843099af110c66b843b158d3646165800697ef01045fb4d8580ee36126c7c07100da13fa6c3c3bd0bd2361603984fe9afb359c1ff4d7ba64e3f0c0b08f329af3051c17c42b185624bda615c31b064230aa6b5c0772ad935a6bae980e9abf05bc79e4d59a11e3d140b490569aa35a4c73842b985720a7a6a6d6410af935260ee8d2f825e482a2d5ca890b562a1a695c023035532de65b8a5c9a43083c10b861e9a3b563c04d4d179fe6057c8334c758c12516a514c603317921864308a289883310463a4391875e0e42685d5710cd263e2682c2a51259100632084009a03188cacd93d88113008c044956899ff40b488482d3219533ee10c971299f31894af295a499ef36ccbf98daa99e30114021803f1f0933b60188035005e3cc20e1c1e303852fde0228bf698eb31d47d981251f99335e2218ab2879f10b41d783ce993f051c0f482f89623327c58a85b31621335625885a6996f32dc887903b0596437265bccb7205e0b1c8124cb785920b4c8664cab85920b4c8674c9f8b72523a648cad1152a0c74531495781f2255a645c0350066407a63dc04118f50f3e3338431085a0f3c1c7483d818220f2641c66927513096612883c988304a46204c25818a3092027c0e1009d32060ea81dd215131ee021803f1ee531e605c80c31ed531de3258d7a85d70774175485f8186217a63ac12b0252048480c4c6f93422d3262ccc5922f20e748ae4c59874e0e648b54443888610fc5554c41825e048c7da40c7808e) (ReplayFast.packedGroup 6 0x4a45fa8fd28327064c4804ca784fe346a61fca9b063a29a20e8c1db03a12da61b7835916d1286e50d84d92489286ea908d54888732bc26b8ca68873110c21c49ed9c72295a4dbc9ed20b1175e50d81fb279d17564db909c8b77175c2ea807886bb16ec1ae8c3e8d13105c34486852e6939b651496d9007939ae0ff95d4867f1c9c196826f27420cfc10d8c751452286c0ca48e18b722382734c62511912dbe5b7831f06422f0a098c1312089399e13e83449cc7149c8c24d8fa2fe412424f9164974b2e9418f8c2716b20cac66d485d893e363a01ec27f0c6a2174110825f0079398603a82f89cbf44e472ed09b02de3d9272bd09902da403a726d09b02da404a51bca3716452cbe7268b26859b0b346158e5706522cba72bcc2b17593956aae83348f8f1f1ca134e4f81a654ea726ca8b064e2a8a4d2c9a5133e36c45544c6f98de290a0c3cad5030e2bc2175c13305d5392e0e58b1a9a0751ec35b91a8992f078caa34b8f992e2e3c6814e47b0c22a9a59ccb3916b938ce7198b289aaf2a5c54f835f15250d6e1ad8d3309ae13446ab45318a624262722c46508be01e2720c1fd005914c68b8853122f5354e228973d3002184c10797ae932317744c84a37946e354a71dcb2b15522a440a68ae49c732924520814d148538d630486110d2538cebd58aa69c6341c47fe81651ead381e32e84511c0e4c62715d0811ece059480a417f9cf603040bf4e2983b6074c0e690a28beb18343028d7f0d19122623d85f4819b03342444e278cb65eba712d169231216348774e1d8cbe63f270ac399073e4522708c3bd07721a52703d735085d380e023804d085937fe23d98d09bbb2a8c1948a5492130a2c4844dd9851220226ebc71d0dba4f1495043df87be1a4a6ead30d0c5224944424dd3a3561cba6e8cd97104d2d563148d9a8f130a24a744173851605cc3c4878d238622245aa4439957210e456649918ba65d144c84dcb99860c9c6314a05972a2812300c55f03ea1802120d333048105ae0b5909c9b7b011c6de4dc99f56412483e95292135370e1648fee86fb0df497b416ba02a05ac7b34dbb8c4a48d26dac47b27e136ce3238645164136c64d0832b148508be7ce822f04663e2a4ffcfff1eb20594839495992b23f9a1bec9ff21010d361a6839706f934167dc9033207e4084814839f1a09256e4ad981e9b5b0f249994d8f8f52002c3c141d183ae07740e882c1214d361e8d185129acf42fc15290149ab303bca784d4d9616486c56c43cfa89a0f3a666c71f30c930fe3148c3e93430c944d04c878c4a6062640c1212b010fee06783fa980335346004bdd83b232022edc13d18f904a60948bdc87970f2cc5b40098bb600220e2c6a303890a3e351828e81cf1c749a340438086039a10fc1fb043d262e319898a91db1b5c4764c25984a44fa61ec0451b591dce307861908691336c5c872c88e75024b7284cc84d3035c23940a3816e028c3b9826898031854306843097530b24163902690630ef438284fe8f2345dcaac91048b3b19acc66974a892b20c42ba43d387a6125466f8325190d12561e98ba8880354ccb4b96d707924e221fed23324761f920bfc79102fd0fe6301860b04b10f3eaa181c7052606e20d2ca4313422902004c1a500110926018920c8143008c0cb888c807300e40a083f90802028496b84f9049200e40a086670b3a4e0c28b42498802028496b8039028213fc1da866f280e361c94e86a70cce30f430491af1ba9028620080390282501c267839101420f3cbac82491c4a0fe6bd9810c879f02842009407072200e40a084cf09f25d641fe83f9079e5df428695331c490ff60508d8f00720504b3983f887f75964abd43f9814200e40a097590cde1004a038d871ba60f3c6da96b302c226aa1e7c0a1007205043378401280e361cbac83fc82b70204074815a847f0fac24a40ad85e20d22050c40127021c9401c86e91acd00e6a2a83fb180202843378401280e361c05683cf07ea00e4a4b8de502ae3332050c0ad18020fec1fc83cf08020f9411f94930f2e356427b84f5066e0cbc0504d59815a30041fd83f90f2e144a1fdc0ad00720f3c60083fb0cde1004a0380d12a76026c6c380252d3a3794666cb111373427c6eb8d591f910fee1e780ad07f613dc27a8ddc8143084c4b682b701410fee20093810c0630043cb8514847f4ddc11f9728879f0fec0568401280e1c943378c0113724a743599587079e0fbc6e849b998020fec01c80ad0802501c3378ccd1b0e26e415c4c01880226e401c8da88f2f1b148cc43fb88024b5c05686e92a66501c1c893810c1a524c19180390e4a19bc1fd8ccd180236c46da8dcd23460cbc0b687969b6302047014ccd87de3842600c03905722fde38683488f2f31c46d843fb8802524c01c8db281431e5c45c40398072100419d87510c22180ca4996cd015a0514050854b17ee5bdc1fd4bf786761d3c3a8854b0c06501c35394932cba084c3ec85831ba926e6a4b8156807319bc01c8401280e361cb6683fd9c0e028201ccbf708024e0430886030cde02b496b89b9019e05140c2854b07f600e43d7954b03d6007c112403997ee051405680cf030a100433792d713724e04308854b29261ba419c860307f6501c37a803907aa0e449bc969707f92fde0568401270219bc96b89b9019e0514b2e818512ce)) (q (ReplayFast.packedGroup 6 0x7444988c7b0746055c00383d11da61d5c3b7877d0746000c24d852509c6101c7d3951720f1000e3d480031cb53c1e06799169cab3c245adc5db2c6e0d221c1ce55019e24746a199170bb6149c29481571e1e1c8c20091a12cea574c1a086a70d5a1abc28884c916b603e41f783831e0d3c3e72a85db1e13055c7744dc98936101c2898dc89de300840854e558a5238a439183452cea574c72a85109c53055c7784df3a34e4c6404d4b6d842e03445b697e9289e348265bce290ec52dbe09f82f896732dbc6488b39087e32da473d45319f62a2a461ca2918ea10ba0e9cdf303a51266461849911cd392e7258b129e0f025c1e4957f085e07f4026802c935327b471d832b065229e2263cb2315162c9c1818aa288071bb42628ecf098e01344d484029e0b097c17c4e618daa56f437f4083acea18fc3d78082902b0e9440a84e680ab473c02a4dfd83e239842f5417d82fa05ec9c64c359bfa30d277dc031006a4012169c2d321a53be677c95d920b13be60b1816f1e813bce779910c9deb46b43b04ef3a11605b47f74cffae8e384a67dccfb19fe40d416590d490df21bc4aa87169de3144c6ed4de39bc6059c82c4e139c260702777c5130ec1384e7098f4702e23f52776c5131c993bae0b18fc89dd3144c6f6d01320fa059c89c47a99b9a1ea46f64e5b9fce1ea48154e219c42396c0af8e78809f08bc87d90c9046e3e4201bc037009d3b7e30592ea9dbb4124876911b220636447d54e0f87360e848a54e0d8e4659d4655c0d1195537ce6f9816902e23ef26f9cf2d02ce3ce268bcdf302ce05a479a4cfb99fe0b24163902299573aecbf44c8b8b363ea24a7ccab175240c23d6d00f02e23d8a166c4c71d9e1b044ba426d87a60b3416e894e81434f74aa180a0800709b43b187ad0006549c6454bf59a2e24d40b18fba913f383444f8e0f19f500fe01f8edc825304a45fa4edd84664e62767c6a70d5a131a6aad10b1fda059c83044b7896e4bd25d9cbb317f52fd65fa8d55024e3eca1d1cedf1dba45b41d1914c9a2f3b3c8274b5996b2345a76fc3a51dbd368e3d78da29dcf01d40844ca5946e10fc209c4131949013e027911f22121be48924edf873e0e9c8a94edd87420ea48a74ed989e613c403c4d179a2e423267bccf72a753b5eb498e649d8f3b1ca0f4ed580c2017c17c42a7854e3f5c1508fea9da315fc2644ecf82ce3f2a766c19101413b2637289789d8f0654bd24ebfacea3afa5accb5902c605b47e04b59a0a6059c7e84b4796b22dec0a68b46972f16cc2dc8b969d8b435c89082371f290456086810b2a0e0452273c3a509cd3b0e1d08043816e010a75fc1ff0c7e28a463a861e9d7b44cc24f90369d77083cabf4eb79d6e41ba75cc13d27393ade6fc8ff89d6b1b744a149c99b2e27225efcc3329812f06038809a97672f7c5e0814d176537fe2d99595247a321a31bc5a9305e1c0a2f8c7032be621b42f8863692f325e498249cb8296272a692c52f1a49313e627873e9baf16a438145c38636170a66ec47d11752ce6190945306362ce46158cdd32262a82444c88925e5213e4278cc29b7320dc22445c388fa0a2c0a785c29b3b1444ae94b3197ca05345dd423196720c8418f8b30814708c40514d7791f65e8c0d54d3192ba0d02686c6c70bb24f1a2e1c5c32c8912563118494871f00ac1c747e98dbe34323d0c6df0f4105d6a6f817506b21fa2691c6e7176d347e31786929a1b1954195828928de63ba2c7c3770b1d17be44393d70bde1a92680c65f1ac5313e3708c4e99ef09f45c04c1b81fe37fa220c55f08812fbe410889518c12ee62dc8d00944f347c6ce49699a760c0c62248a58ac2375a427c30318c51e8636a86e118ad1d962af884e82c342447aa816120dd17f66bb85fd1a611d867b2913902e2404a366ccf71b7119ce4b680ac8b6b4af4bf5458f8d9a08dca58450b8d3e1a64350850a89532ee41818c1a88831c84145951e887b53fc63044139a462fbc6864409863e25a20fcc6c70e1d07de2b0871b0c4a16cc36b95a5026a22144418843108e20dcc1e858f0cf260dc37d81cd06ea110420481330ec221343b287a103ea07dc0a681b6813f0ddc32786e30ac211f41e28a27103e20743fb88431016104c20688a51102128c2548673087a16d4ba98925199a1dbc0fc809e90c30a2c4304eb188f20a248c84b378dc22cda757c1a92fa93aae4f89232966f0a3418f8b369bab157c6ea4807900e5fd2754d2591b05265e0a789970f89350690d8d409b5f36bcb8d449db06e0b0c24e4ea7abce4f5a6d7cdaf306d1f16396887d24fa053c28485070bfe1a8c3e24ea58c8233ec1ff4e9b85123a6a751c6632fb13a7e35b87128a17170c28548c98dce232274ec47d0ac2232274dd2311d27224444798911265170e39085c2944f053c5134bb5851a2ed2748c9f131c53a362d48a169d1711e4aa64e898dd61b1cad84e87a79222424b4c9692775218e373828d10c53a16b3e8e649d073fe4848815f20dd3a0618f95a491134acc44495a49c9b393489c4e579cae44da73dc28d28ad364605b8d909cdf1824308868c9c730cac42d4d8781be0aec5eec6b70e21013e8329109206a449402790d483a73d3c7f4816520bd00de89e8ff9221a40e498481dd006d07465ee81d1215e074c8794c25984a43ea611cd8709f1090e61182429aab) (q (ReplayFast.packedGroup 6 0x1afc18b487b8d561acc38984bd0c2e1afc1888337025621ec04096830d661aac38786bf16b246a4b2644bd8d563c74359853d0e2612f45094b598c1a185c30286931b4e2232509c15702562786742967d1c86059c700487b8d6618342b385690d561c3c2ad8713077627847278d63275d15f6b498ed71b9e05a472144bda8f658da1fdca1302b71acc35596b32ffa1c4a095c36f06b21acc35585410a8a151c99a87131b5607c40a1815b0256033c1fd96e72dae25542be8e531e063c2c70c8ef71bea123c2058d09029e326a095c5450d561acc389815b0a82055c09582f12cc5056e30b86bf06720c42095ce531bc2059470c406b84fe01ac71384bc80d712f4392865b10f601ac5ac8dda80d705ec32d806b02561572035c65b0e4a056cc11806b04265ebc10c88da897b12f40bd80df0e6a144a5c7c01b00be041a5adc0d11d762e4a5acc0d307de2e4a25ecddb10f6055c50a87272b0e05ec14880df1c9a5d1c29385290a2212f41f294ae93fb055ca9c920690f709fc43d44439866110a43dc16110f60d124fdcb0b13f616b44fe487b9cbe2d640ab485f80c6018443d47db8ace15a458d8d5d03962c4a39cc7db1c391b3632d84dc8b2f3dec26e453bab06556c2194425884a197421097350d250dee1e1837a8873522c2174037887200da24cc94f22850f8e6f482c905a50f7e7198b2c84e7196c68f426184e609821b6c63307be187a134ca8b30d22a8a0bdc17b2cea09a42b385691dc6357460483210d9909a6306905104fe593468d417b8006036ca81817a82fb0cbc8dd417b8a26036c1b68ded0bb6376a095c7271c9e07fc1f040db86da0204001872701b6512c06796e703fe190409591cf0e7253c4abf9793053205ec910412b8a2604aa0bdc1ab06762232095c00306da020467180030e4e0db406d927b2dce07fc0be82690c8231f40a28f07289646b4ac3817b02320f8c89c91731f56446c809917f074a02e401882a305d6461c2f495410b2e04aa134c26907c105f6001836d01b607fcb7387270a762d6a0bdd2990a51036e1b680030e4e561c5c78bf5239e5124009811916ea32dc8d091bd0c7e5214ba394f10d4e1ab419192532f26285429485270252036c0778d4d0e8605ec121989f24ce126c44888950bc2109c400875b0992316424c84cf28be14cc29a96ab1af2382442f8d051de635f40be4cb786da325e50a8e4c97eb0db450a8eec971f471c001836d16b223ec13f8e4d23ca0d22085c02702150db61b6800323760db40018b8f28960cecabe8be19452086c63a922b03552f7e19795fa971f0db40b04b7596ea1b6c3708b2a96eb2a3436a8a9096df269c53b4b6dacee373c73281711c01284eabb8e7086db421c001836d237a144c509436d96de49ec509925300061c9c197830d0a522d6428991cf06da144431e83c907fe09a45ba4b5996da2d625b7d65f1c252db6393832f061a2d6eb9e852896b32f8428a4b3981ae47aa509cef51cbd282ea27842e931b008c00c802104022632140c6350cb65fa40698280937343846f5903c92633a0c6f18eeb1fa92456bd886950cb20212473c07500ee0be20cac6af0b3e06521c1cb3b070608c244fc3ef08d520f65918d2d1a811ea65058a708f3b0fbc7d144dd8d2a55d434944c1a862350a134c41f04d11006190831f14bd0e0e1948e470642297a136cb8f1a0d074e34a86590bcd05eebee8ed082731ddc509403799ae2c22001c157000600dc19e816102ae000c01b833d066e07b409c8b6f257609fc7149675239e227c2f089b916222c8c56f8a7115fa2f7c56641398a4e14a4001803703da0cf4137820f042e09fc0bd81d302720be20e9c15703a61c8c8e7812923e617844dc8b111c95074eb4b81571b9105ee0f68b6e806f130400180d5123a05ec2008383006e350c3d48eef239e468431f86a70d5a04a43a698bf099247ac3ce417b8a4e14a40ab87a90006130401b81d301aa350c48e840104de3adc4ff817b04d900de260800301aa247441e8401257649ec1c192e31c5a1c94ac38d430f52055c1378213000a227c01b91cf09b9001e0038aa489bb35344f6801716222c8c5458adf16361374589489f8cce14845b64037a4f609a44738b39006d20f6260800301aa350c48e87a902ae149c29482171dd21ce48d08e0d084e1d023d4c003098203540c444c186861006001833b02ae10040b0417b82f63672200c003067609bc19a87491c520e9e10b8e0d0e710e0e13f800285631494b9d85288133301c1e492191c0d000e1c180990006055ca2282b0870758dc04c41619df205821abc65b0cba14a20e8ca5516362454551417b8c7a46648e786a70d5a132420c857f30e104a6288873881f354d429240998006026402a944b0691026604c800302ae144c2264099acc60d22003c14f15fd000e5ad83830e4a055c72a8401234259d4ae9863f0fc2473c35686af0a220fd41f783e50132025c7138003322e0d145ac883d0e923b546fe861f113e3a9415c89b903fa325c59183a71a82001caf481392ec6130417c933919e207245fa876302f613847ea816720a9001e5ac89b9074e0ae441e80f918f600b41ab966b02524ce465b8bf480070e0c72a95d30a220fbc713809907ca0fd48e7863f2cea10045ad872506920d04a25927b2e0224740c287490bd6047c30f889f1d4a) (ReplayFast.packedGroup 6 0x2bf221cd59510fa462cc7198df1ac10ff691c8aee87f71e849ff923915a90fce5968b030a5e156429683f331b62c9a1f9c40707aa23cc47b869d16562bd4572916f212e1b649c5938f018616fc2e0886d0e025f5a1acc00d0a2e156429683590c66148c98c865d2c1a3aec04c43b7938a2a3a1acc51706b20edc5808b2d07e6191c59243f3954e2bcc547814f064e216a1dbc5590a5a0edc5928b01165a2bcc3238d3d0dbe2b8c5478a7505123a4c918832b290a29621dbc3b708710d6600685170ab214b41e4850510c20d641f98921076e217c1fd83fd28b229545458adf14e2195419586e11d350fee1fd8625164d0fee42a847d14ee4fc457243b79a06521ca3d82f107f602b4ad383b703de5232282c50510be51ec17886d30e2e16a458186b11b96181463146b18c4a191c9458893108e268c33d45058a0a2cbc24845058a0a141e427862508fa24b44fb85071042221c9eb8a768a0b14b4a43947b05e21ac438b85a912b6141462d852d12b621ecc538d3292b711f449689f710f6141c6168821110e3a02496c64711ff57b44ce8a9690f727dc283881f1042210c4438e81001a2a84953955d16bd217e57e862510bd218628b85590a5a10e44308a8b14e22b7c5778afd0dce0c846ec48618ab214b421c862507fa217e42f86472b2a21f48c598df189d217e69f8bff1aca319cc53832101fe4f5c14488c9110632d4c2e855f05b2364c7448d8a90ab34cc6da8bf088730f246818a2b290e02b41fd97fb24a61fec50a96f108710ff61fe884f95ea141654086e127fe2b521fec3fd10ae21549c7918b31be2b921fec3fd24722a421fec6250dce1414a4383fd1455141691c847d0c4a565443e927d0a0a17ec4648a7687fb0cb41918d03015a0fec13185a907fa3acc33d460b866e1c5a212c00d0cba182c30e84248fb72b2c5678ac3093a29f23cbcae715062bec57e849d15fd0a0600687250501098619792bb0cd20814130922c8d7f147cb918ac51596298c3718e9c897b12f4941442f86562a02212c425085d1af61b783188d674a7c5c093848d2318bc34846ab8d9224c234ecb2b15ca134c57a435b86b62cb230bca8306562932240c84f1b3111fe240847e893b565444188370e3619142d9849d2e35185636b856c8c1b2bfc7488b028b0b5f842c2460595fa39ec55141b1836216422facb0115e62a3c71c8a5884834a3400680cb048115f69a99359155515b632298e48ad32a5c1818a7e87f70fec38b45678ac216cc430450194ee2b945488b2d07fe0c8407f82890c4a32d227fcd13165512f6196946519ee0cfa248caef15162c9456f98ff15450ffe53b8b2b05ba2a421bfca3f14963154524436f8d5e3a7a1adcad115e62964547893f163d0716297835a82b7380c4ad413f92ee258203ac2d91869012e03a804a820b1a740e2404b80ee263a006c00d1e3900de22b852c801b003402f804b00ba388c01b404b801a041409f815a806f0034609803710be013402580490ad23c4c71f8b9517063bf20adc03710be013402486b30d7a159c2b48c050a0238dc4f189d913b616b4790413f801a006409f9683001a4c6c2be413f820a00dc006885f00c60dbcb45815b027d0dbe01b885f009a01242b38569182658fc4ea89fb1ca1041601b800d10be013402580490d661af42b48105180a0dbc2a48e371bdd0dbe00681050d7a1acc602805f00c600dc27f8558820b00dc006885f009a012c031853d0a7e17d41b78d8d097a3b8c109810486df304c01b885f009a01242b3856913be282450e81cb1ca1056e01b86bf02f62db410982be801b59d4006413f806e183435f86050d1e05ec4f08b6d05760bb4ba38dc50fb50036289800d0a7e3c8a006c4912cea38bc00641059cee05bc6f3400d8c2a00346fd8e771dc6058c72c400d801a0dfc4f0400d93c20034082813f006e183430b86bf0c0a15a42b6836f04260afc1ff868d0d5639f4b388c090f2e056a355c6bf066e507c0ab43ff8d7e0afc0068105027e00dc30b85670ad215b42f086ab1e7639f41ff436f806e0dbc1ac860d0ace18142b486930bc2363443d8e1f006e159c2b496c290f700dc2b485670c1a181434985e11dc21e5e739816d1c351aae01b8d7f00ea07bc01b82f88c2b2da428b44bd86de0d642b38569141e2812248c53d1e450ffe747892d1d59056e73f892d1d2904fe1b7839f07423c02082d6992d3500de09f8037028a0414a618105027e00dc705812b828a31f201bc13f0256056c0958037027e04145d396b30979056eb59857c806f04ac35986ab006e1c441788490806f3c8c01b810506de0d6430a860510f60ffc3cb851902b6354243dc13f02820ef438686b30c1a1afc2b386050ad21aac2488b8f00761a4c0dc81eb1ae91246a83813e806f2db409f9641020a1af43028491096a1e5c42980370a26357a248c13f020a1acc30685250a4e30043a6969704a6124201bc13f077a0414359860d0c0a1aacb2e96d7007630043498da72a7600dc6db413f827e3a6225ece971ce104fe09f83fb85e258da09fc6b30d561c4c095813f00e2017406b88ff266904fe08286b30d56645c389412b9c9a468c28981059e4604ac43d81050a7a0fec6a841058d661aac3898a13027e12f4a3d8104942721ec0958b6c90f721ec0ad84bc90f721ec29e8f1c90f721ec25ec617097a)))) (q (q (ReplayFast.packedGroup 6 0xdfc36a85fb0caa07cc4339231111e496455c857d19e630bcbc38bce8afb2ab423d857c83e7004c32a86d52f6607cc56f89b127262bf20f9c6550e3a638c3138893111e20e4423925903e61aa4c128af88d5334243548d3683e74d641e1869f109a14240f9814b0d5517ee52a98e31126223c42392590bf62d84599966116c517ee22c8b6b0d522e2222cd1e314910dfe5bc8b230c8e0dfc55d8b750c8e48c44dd88930fda17ec68a84591a7517ee323939315c10dfe5a486e113c50a768e7850d00265ecc8d187a106fe27ec2fd842f155e19549188891100227645028be71a4e0a746ad4a058caa4954694863f28c117ee1bf89fb0caa1e8450288672462223c53d8ab10e3a11f49d385fb293a2982502c6550f422814ad68a82940b19541959231112220044ec95ad15ae4c4c57c49fb8caa1e845bc92311122223c92c89fb15762bc438e89bb26b62fec69d84791a4527ee6188c4931a631924ddcd8931a6351a1bfc9bb14aa638c448880106fd26ee5bc8b2316ca2e145c689bb16f9278e5bc8b65171a4e4c5be408fa4a6023a4f0cebd22591eae5538b290f562b8a4efca7915421274552460b86d6182a4edc0ef26964edc98b49d995be2bbc5918c5514e127562b081f51ce926360a78aa6801b00344c640db801a036a1b6c00d06d90266006809880d7003403544b7801a12da4e2c00d195526d60068eb8934700349ce4689801a1a224cec00d1aa5263e0068e0692c30034690495b801a5fa2128c00d04a10b4600682d0879b00341e6425b801a096a123c00d048d251e00689b491b7003446d4921801a2482496c00d2ee5033600680cc921300344a34571801a15c2049c00d0125240e0068ce691a3003490b48c9801a5ffa43dc00d24cd0236006808c90e300349404861801a234242dc00d2ab92156006979884ab003412a4849801a5cf2406c00d12051f6e00695488567003415942af801a0aba3cbc00d2e1503ce00680f28f1b0034ac346d3801a53d2361c00d2afd1ace00691f8856b003415a43e1801a0f82327c00d238103b600680ec8c3f0034900453f801a187a285c00d0d850fbe0ba85170a7e0fbc84e8f6702de44ea1acc2ed05de260a130c00d0c6614b413083c92e7a197498c8e071ef63aec2bf874a84c30034319852d0132197475d931882eb09840ba835916022b5c28585c7968a2bfa285cad70ab21474a4091db150630fc54d8ae70b8e2932130c175160205d41ac85170ab2147428f832f25762b9c56b8a83158a2bec23c86e706ee1584327826115fe1e5c26988490b522032130d481113a29a47348afc82eb0d642ac851f0a3a05d45688ae315e64c1440f881d1046210c40592b3151e098458f86ef0cc24aec8ea95df0646296455381f5061109861bb826b10e229648ed8b2882eb0d642ac851d0a3e145c0ba82610aba061c28586d306624aec359930530f620843128887315a2a8a369c1870a1611f42fa86252bee2a5418f86d28a1711f438f8ac115c22a5c53f83c526a61b6418f814f051a142c9e04261a902476c20082610da6366c312855d0be91b4e5618a9514fa171c52345f584d21242130ca9714fe514452441758ab2147428f832f04124aec0ba82610aba17d235fca7d0512298a2fac5f50d664c1440f88211086221caca8a5515162c6c1358aee8d671f6c56645f595aa2b8456f843994fe127456e4175865e4aec28e948123b6589444e84390bea2dcc23d94b9103e2074411884310021e340ba86b314cd05d619080ff02e91ace5378a5d04d628fa2fac51f14fa2b3431286be88732b5456f8a6514fe2b7423e86250ac223221dbcb4f16e22cf40a68b6684c30cbca72826128ca1aca1acc5f516020edc2fa843906b2156428d86b196521ac45f78ad08d632b8c9828ad0876f17d45808359144a52942fa843915c629d4568847b0ca60eda2fac5f508721b4c42d86b115fe2b14630843d111e0c843ac8a692826568457c46b190aa1ac442fcaff168a2b5a358c6b111062bfc57e8ad70f6e2504541861731065194534485ba5be0d6242ac88f0eb21ac4aca848189022c8a369c359087217d436985590a362154447875d10364e3c190814b14ca5fec18f8a9690ab4a8442a86d518c24ffc5604855959e2c749ef8f7b16291b4e1ac84390bea1b4c2ac484f952a2b3c560814d14f91f1652a927115151b4e28d86d3111e1d649c7959515bd1b4e369862531c6496c56746d39646318456646b1ab2a46522fac43906b2145c99694a5144a17d434e86330fde5eecb06830514d22a6c5268eb515f50c1620086b10da6053c8eb8305148e242451f46d3952a2d5454f46b195822a5c56d8dd5149117d651294a50bea1a7634e8afd150629a431286470dc22d4a34ec69d159a2a2c56f8a71260a1b8423d8289104217ba34ec62524b62b04a388a7c8c0b191c09a45f58fde0fca21cc43916591706319960c8a0b0c7c3e2443996060d642ac851b0a2e2b945699305103e20844218887087256545934439af765ec413f8a5b0cb21a5459085a9254e2a421f9c27f1aee0bd41a443598a2e0d642ac83f308722c04006855907e610e42968505164a18ccc3e93190cba5eec14285c1029e2a9c3938b5b180e02647bd8a188b83296432a85f48a0b191c5948ae315e6638c269847b31c22244c639096887314b41fd843931b6) (ReplayFast.packedGroup 6 0x501c3308cd480cf09fc0334507807a15521c0c51d06fa0e02033c32f06620cdc28380668d3309f433094070e4a10648f593a50a3a0df48fe93e90c9f258449687f88a0f2a9455186250c9e505442b41e183c2141a327c263148618943278aa10c9619ec2d4980f03c2550c4958a5f05ba1004886464f900e639a033c32f00ce1a9c8d08aa688d7085c4e24381a4e6376a033c32f00ce2a92121d56b07760eb43dc406786760cbc198864f1542501c52182630db61a6455391cf153e2a8c3258067153202bc1c08a9d15260ba4ae68eda80cf2a8c8e78a9f280e4d8c28e8243152a0e0454e939f26ba019c23589b7212a058c8984381ab5605ea121d77504860e046b440af8cc202bcae9469986760cbc3278aa1154e1984a0398c9015e01aa327c331065e290c1978aa5065e0c8c55391cf153e5ecc13f8a5f15460b7414492ac8b430cbc45c833706620cec32788b518861a6418f869d0b42246c0a6890c8d3b28840a689c28b4307d40da86510b421e9491288f111d2473cbcd88d88d33468c18f88f08c9f0cc413188b5114e310c20e88dc8c43488c97494c68b4b490c14e43ef8a8214f41f745a186860d2419192f88a1701249954473adca11cc27884c4855700e4a40419995ee2b649b181990dda0bc4255870b0a162b1c7648a8483330bc4a9e8b070e1612c437685a51c2e1684155860f0332240a285c2870a161c9c4e38bb51785185e18f875c8c0351b448380e913f9154e01e8552885311ec4e440af885200f2045d411011602ba2fdc5610dc63a2c44045678dae159a2f7c4f109e634c22e3c43f2be90b96092971505c9141eaa1892a8a030bc4968422f845e43ea156c31d2e320a2c15641cb8a02072c5cf85b9174114065cd8b97173108061008e40801702e4205800a892313ac277895c88e300f42a4837d09de13ac4ae869703422dd42a48edf0e52145cbdd93191ac61964238849115fe2cac5708acf16f2625a248c5a9099e124437d83491a72576ca9e44919522296c59092a7108621ccc6a834888e30cd41a243fd8a7a00f21fdc65d08610df60d0803d0a0e11c429e9497099e1ca428b850107fa0df41fd8ad715ce171ca3284908b8f185ca0b45018e522b945938af5165656549c58501110616e406f8801106e2c6431c986287fb0ff457e44718a0e00f429e81a10bde0fec2e384708bdf1ca471d803926f217d2283c03d0a9209fc34a96e90691130e31085a92be1068601e84ed034213dc27a84c30a0e00e45728039099e1c6cc538af50dce19cc53b80ff0512124c40285ee8a0f130c0d0803d09da00e454844c3807a13b40d08be306f91246aca8883100257b423c91b714d10df62488a7e857362ec26141a18c0200f429e82b92bc613b42a48a8b290a17ec3948517164e2b7c38d8aef0dc21c9c26784790a0e1bac0498afd311a295456681a10792198c0a584312d2e0df22fdc9af164d141e23c86e112a248c452a8b1b11221fa44008a7109260bc407d890689232a0caf68a80868f31bc4cf8aa8857300f427b84f512da180401e84ed0a7a1ca415c949300720c8c24842b98bf6180401e84f709ea152429e86730c82541c15c8323165e0d1c38687908573055c27687290a0e124415c870d068e0cd471088608a0f1c6c39484910d3a141c5814601807a13dc27a854912ba2fdc34b45fb8e52145a2c2c1b521d106f631785bb0d19056e24281bd02b515f6a95841790aa105c95f45658712502c991842d0c1201b432744bda6460eb4b95934d31090ede324864b076d12060a68a5c88e325a4654408b811614fa1bfc5a90b66159213dd7b3179100f61f7803d06fe5e3413d8ad72346171a13dd7b304f614345498a61155a053c07f831b31ad09ee28683c32f66468c8d086a70d964d5c8ea89ed04f611c40a7982103ea208c95989730eda2972238caa3154a2a546ab8a9f087616e44d9427b95be299454b8adb04f6192c18d860084f7189c3158d4483e72a4c53d814d157500f61f781f30a1a5ecc31891a3234209fc36583492f9200f413d893b00465a0c5e0891486ff0fbc286829daf4618fc0ff95032fce24ec03781e72f7107ce1f781f3053a055c0b089312d065ecc778429d83e65ecc14e832999fe24c214ed65f2a0507ce2ac850d03e6055c14e837f08e22ac48d18329164660d464a432986522a4a238c37f053a468c2388481097a15f41818a828afb468c57f44bda346331465498e3112620e4c1285fa88e3468c2388b23306a2a8a238c4710afa0ca60a7832888e3191c36a98e308e212f22bed1a315490dfe8d18a37053a27dc194d1a3234209bcbd986cb135637f41a4429d8ab20a74194837f148a2ae436a98e3111e49642be8c8f128621122bec5850afa11f423d851b19c90dfe36a837f0caa1a646ee9231111e49643548cc312862fe2354c3c323c65e7c28446998caa1b54c718893111e20e492c84bd15362b5c4a1982514d2643457c45fba39e330225ec3c324aa142422cc14f152d0dfe36a837f1bba2decc4e8b8a86ff638c447925908b22932194cabf053a2c9c1948b0313ee0f0c284882325662b9455497db03ea2c644b9990d14ed0ca65c88b7f13ee5f6c8e78b9c853b468c5918b2b1576191c8d1862714ae2bfc5708aa50786053c194978b0d324e4a0f9d1a30a1a12f48e7850d053a146c00997b32346)) (q (ReplayFast.packedGroup 6 0x1f3a0b5ca8d036a295a0a4c183030201e201dc4ed0dda00ec77f86ad18161c5c0a4869508ce11a4246414982d613b401d871703da1bb477f86ad18160bdc01e8983029105ae276803b0e2e0cf4276803b0d2a151c130403ba34600ea09fc14f154100ee09f87ef007625dca5283f2827f13b401d95c1003e148c4bb817508d21a2c3438681027e0cd44ad8251302e15dc10f403b803e1fbc2d488bd118a234c2f288d8803f0ba400f899508c2148c01d86ed0e0a088c0b5852d0ab105ae0b5897684470f2432e8961263105ae4ca82e900761bb438285d308c21704319973118d254ac13f8223171e340c182403b80761184b98817502d6007c4ca84610b82033c17985410a360d4cbef848a86a7174c904899106a604dc42942f382d600ec130c50b12ed05ae01d846105e60ba429182610ab2007c1f289950c665cc40c085230f1a0fec2ee85df0ba65b04478952b02d651ec182d31d2f4a23e418288d285e7148c4ce846100761544174852c82d71a0c4b0403b803e26542ef85dd09ee1c2427682e908c21704b98816b2df200ec6b193190cbe14b46d0837d06b505ae174801f132a177c2ee84f7018e13b42308c690a5a23040268c70803f5cc40b582f312ee26542e98461003e5bcca4597b085e711840ba42e98dd2196c96580671ac505ae4ca85d30eaa148c382854b012614f40b5417582ea156a121d73112d6259c0ba422393ca247c51e89ad144624fc4b141498e2e0cf42ad40af895e12b4241848509561ae427886ed09e636f4276849b080e10ac304861d07924664458850f22e6440c8b29157209230f470a80c5122600d43f380af0392016c09081252026446c17997d0815f13cc2788047018e3b647b280c91945019e131832306760cbc19883370b42019c0a4828d04fe09f413c80af0dd2468c11182431db21c4c38b94810d8e16a4174838113820dac52c8ad1161a29d458b864b087e4ce44e986230cfa0a8442c87dd0ae90dae312836b063a1e1c99c8a4e8703147428342e9964a29545388b1303ea0c746c0424386460cbc19883370b42019c0a480af0446468c374827904fa09fc146872104862b3456f8b2514aa2bbc373847905d2259cc23831d14e2037c0f087110b5217ec58d86610b461102174d1a3164a1ba438994810d8e29c421d8b1284870c8c19d832f06620cdc0338149015e088c374827904fe1c9401c87130e2e1b1c1748507007a1d242ad860b04860eec20284232a6e193a174c0af066e00e438b948106460cbc19880670292088c8d1826313820ba45718ad1161a2bcc21f84d122dd0ba6312836b07025e0c5244223a3461ba413193632b72088c01c9481074e29241748ae2874f1c4c363828d0e42098c1c08b0d14ea2c5c579855f0dce20ca1c0c62506d60c74bc18bd286d728fc174c64b0701088e8d1936304fe17d2057c27f0292019c19b8331065e0cec1918223015e4d8c01c8adf029a2c8a057c9ed04f209fc131836b0cae0ba431386610dde0e9c0d6869d301e169c9f484f9007216a4a669435015e2c943548b22874f1bbc4f6865703ea0a3413182390f4649641d386db029a1efc56f82dd007229940f0869c874f0e9c57042e98cae07d414685610dca06d411c87a5244a217c4998adf307a2b82111c06706620cbc4f681f502920a3419d82630646088c8ee86270dca19440da8d9f0d3208e42d487a50f460ba492c858509c61be49b18ae106d60e9e982885e84470cc419789ed0292019c19b8263064619842f581ad2a864f9c0f086ab06d6195c11187ab0c4229cc0a68a64844718fc1d382228d5717ac19b833103c2501c377935702f517ae377866106460cbc033814904f209fc146980f0b4e0ec42f591cf0f56515c42f46a9829a2b7c532831d02690dae567814d15810ba69128507007a147c28e95d3030e1eac135985d1581090e39280052a864f9c33086ef05d2090cadd93a506d62d5a34cc651036a489a2c2d80f0b0a189e58e814d15b90ab601c8acc806700c401988eb055a22a227dcf8b05963dda220c6e90e4a037c38883bd09f6050449682b688770c7422043e182f642021dbcb47164505260338331064605245418a4103ea1dc2079c0f325c90ba632083e10445052613f814923462a3a0a4ca8b00ce0cc4197833b04c60ba40a48a8f239e490c1db869914fa29ec21d921d167d10ee39081f514fe10ec3138765150d1a663908b4318ca317c6178c45187207d42af8623319505269b1851f02910ba66a68a8b0662019c17486230d310ba61748699951e473c54342e9951a2a2c52085b90abe1c8413181f50c9619ec42c8857106e212c1748a8126c629f41e28a8280cf0cbc0338a788703254c38b41498072141a085c4ed0071019e354827f00ce468c37485a1066e0cc4197833b04c609f413c86ab2b72259c01e85070e261c5c4b5851d0d8e16a421b897b0776275c371810b16ba334c6588bcb197a331c325855f0c460a2437397b710ae19f2085c50707021a640a4810b2ee91b8e65c945d195a32846688cc30dce157c4bc46ab84f209f48d186e90dc63b649b187130e2e270436385a90d5633646658bc719a2274c99c82a11add1aae2d482630d551b8e8d18263154600e438b85a90d572a9c521864b247d1aa613f80670dd2168419b832f01be520438881ef04fa3b6401c8aa28d3b) (q (ReplayFast.packedGroup 6 0x496c46043298cce21ea14fc3291c99006698d801900be01740c28019009a01242a3854f0a9a131414f40199bb60064b418160853f1104466427184fe0a7a09dc05f00ba061200ed31b00390156026804718e1007602a805f00ba018403188f5116a007413888a724e2223c3ac9463282622b409d97fb0e2a23a209dc8ad092e236202ac13b06ee015402f805d030a01aa09dc65b003a4c2c191813b113a168445388b511725b640fa828d146223621bbc0551886013400d80190a3a147c0aa95fd11ba233446088b911a60ddc0a7907486a322d446e88cd1182229c48b88d280ab586c02a804d008e4bfc93b83230cb6007446088b9027616844538d63081222f202acc6d0a165db4621866f009a011c466800911ba23a426b915f11820d4420288d2803b23c4b038019003a01848d095d304fe5aac2e2968300a904c6091813088e737442994467a302300c8b44333a37e1cfa138c1fb04e2197c998407d866601f2172c62b05c9110602680491b1d10ee28d8e02835f0134024851d2e9901f60d7807d10e1109e28f8e02884b01340238a0b0a490d464728c691179093e026804722ce3eb420591748277196c621804700c209dc19893a881eb1924a1240d98dca20ea065c0f508ea054a057cac515562b045038ac880231b54aee8940801b1bcc3319269299e61040f283bd001a13bc1a8845300f24bfc21580cb1c69003605795a90276533cbaf8663299e49a40f280af2b5204ec38480d900221dcc00640d98856186446840afa99e0ef493481e50de6198cc20824f2ebe01e405780d90022034c64e97490441093e25786ad0cc6109421594a10c12093a212d31f0d5a533c10f96110d0e093e9b984fc843f1ae435694cf24d2198cc0e8965079218e421a853f049e087a057c6ad015e10b21a8d4cf077a49a40f286f30cc66104276938309de53342298079085610b41a88609014a22acaa186ad0b11101626b935b103a49f440588272b1a548a1f2d2a90e5d07f632081fd0a7d0f7618f92a92b310f4632086d286b715fc21242e588f60f0c9f242b18a820ff20ccc0c901aa116c32e806f00e213741c4895e81e719ac2f640e783b2077433d40aba89205ec0ab89e8801b03cc25d94548013353454291a3161a02ac0048a9d05ca0a3400640aba3462a1458786e1161a2c3c57b93ff15b100260048625113629ac753832f25762c1c2b096250cce2b1c8ed8a4f0dd202ac00492a72f0209ac2d48b0515d21b1c38881990e1d02ae00482b1161a039c54e831f0156293c4448a84815702ac392833106b502ae1588b0d01ce2a7418f80ab00110d6e13781fb05622c340738a9d063e002405582030603342c3c6821a81cf1c9c0738a4f065a5194137820304121e3419f944b17c1039e00482b1161a0c045878a8524e2223c3ac95912826039a180ca8505622c34004832f24fe524cab88a4f161628d458342b1a3463532073ca6b08c62c12007d1db14a209dc41a937902f601ac37782ed05de49ec9af86cc801b515c57b400996120024587865b0c6a09fc3478a852ed22a74006828d259647541918a4f001e1f2c180831f06362c34bd98a6a801f16a442192a7160e17346a6400d80122c3c58486a723422c3454e831f0dde2c1c32d863504fe1a3c2d48a850562277496e8a4e80132c246a68af723462c3439e88d50a4600340078ac70a52039c0048b050c520d6ca418a6b0642366c56c435b8dda2bdc58688d5012613c42798ad90a26395c6cd944b2d821eb2004c6ed0012558c99784f31c89039e39e8af7001a003c2948ac70dda18d42918ab301ce2c14363861b265e03cc23940e781ce2b62007c27f0cba636cb6c8ca72f622acc58285a9086e0f0c0078ad8801b18d413f91d9160e148c57b91a3161a2ba41ad8ac731b600345598df31cd62a7418f947c86b711f436e8d83311a207c19187f7108615f42c78a4e860b03fc7f042eb8522377a158caf704ee0cc49bc936f05622ba4a3e9319156502ae54280ab18762c3a172ca9d150a02ac19291db149d09361d7853d0af104e609b8c15022e0a5415d410f8ab6155c30f96e8814343dc1ad83e5211202847f385db1e9a06240b4977b20b9028687b80a102e23d32050d0f700620f94844835b080a44041ee902b00823b04783878d21ea0a8c050910705d60f440b3830481430f94844835b1e0e43d41ee902b080a440487b810f059643241a080cf0272028412696d102ce417209cc3e521120d6c78390f507ba40ac202910121ee043c16590c906823b04aa1920f049a059c881905d0d865b9a087c2a301ba043c172877f186604e2202c3e521120d6c7608145030a49ec0678f4d0ae23f9c0b890f687e75a0c17980211dcd0f961f983e51e990fce1f9905d02c643da1fdc595084e55821f9ca15126a3f9a1c7c3b11916166c1c743e582de43da066c42101990f761ad891d182a03bc0678958874f086c5148c750bad03be077943886b7440c1ad91010a7a44121adc35b2206133c01e4355804a0d5468e436b80ee07241c5834b170d0d6e882854122050ace06f82b286a710649f44305a1fe4174ba3910285e75a0ca3b879d0c6a0032152c0dd2aa20a9485d42e982aa055c07a941e83e307c44aa426190561cd2128c5ad26e9087e33192690a7e498caa341ed829e26641ee869b0d462084bb585ff0bee) (ReplayFast.packedGroup 6 0x4d6230801f03a6358a048c015017e15bc009813511f609fcbd181ab03d654c4289817b012105dea83966302e904d60098727002a02fc2b7801f06b6144c048c1ff11f61b24bd18c0d1cad005600a91a3165a2b9400a91a3017e29dc2b78629026a07fc36497a32a5a02440bb85132fd905de31483210e5a221c3c580ff02ee3fd40bc81a0826b27dcc5593d6802b2c9c572835f05ca29dc0eb847b017e0f5431183c3130226146708b5f19be27dc491864b0b7203fc1ae8015026a33e426683c504ce099426c9802878702fc5728a7705ca0d7c595847b0abe1c7c2dc894b169a16e438f855f08f6252c644864b0b7248fc6b78263033a47821afc1d700262aa2172c1d7155202fc320856f065a09bc763834083af0bec572814f14ee0a2c18d81d710fa4c3459691a31c75075e93e91c3304e642205fcae5157e0d7c05f82e5103a20040eb42e5a3c62afa0ebc47b29bd062e28d84832bc102fe5eb862b17ca0d7c1e189451292157c8f185e525b2593c40f881d104216a40eb83a90fda200444383db29c2365421b80bf025a1d7c3ca818b114219c43218c1911fa504c60e42d18aaa155c267843705c90a7613082b131910a161e48920822b045414e862300260a148d197a92516224c41c884705a216e42ba93510fc90b4614291a315c10a7614291cf15b50a168d182850b4a33aa142c11500265ecc8e78285053a14bc619933b15f10a762978c330daa191c38e847b2a26122499d88910d42506c5364285a3465ecc539852f03fe1b240bd8b76822b468c14e92431a9a0a7431e83d50026468c08a8b23092e101c1688adf09b21b5421489f313de2e2c32a82850e7d10a626c86d50e3a11ec2448939085211cc6cb828705b21ff44358c730926112407d80ff057624f224bcadf15fa34445664115a4865e8c8d187352c0e473c353817b022a05ec24b4115822a44ec80a816d213a512c0d588fa86b70d6c2944531aa0e598c01e450b8ba61a4213dc29b04f5138e4ef8aa289bb152c1be44cb8de24a1cb03817a843f198439286f30a420e2400688ab2646087c2b24225887613c4279870d009a588c11244919522473c92191a32ba6190426081ff2f4646f4364952d06460fd42488c4929a2311a260cb7510be2a3453f8a5d0dee29e225dca5f06062972257d06b06362a92256c0ff1f91125e27c84e3230112460bd9015227645640b684c121390cce4b28530850b46944488db906650a0e1bc86950ab60a14141805c891b0bc414891a908c65fecbbc96b32a7e521c28096b68917147426544838a3600361c4800c88eb0cb4a32826f04061e341d3447180ce1a4a228c54103410d6e424845104460d6c3a5445d80ce4aea065c0ed2745006600c80ca84870064121414980320522229c019125d110600c8470887700642f741bd803206f21acc01906b1109e00c849086fb00641be41a180320682212c019143d102600c8ed8859b006416643d7803219ca1e6c0190b750f1e00c8d7a85a3006416843bf80320f321c3c01914590e1600c845286f300644bb437780320f5a1b4c0191d410d4600c87d8860f00641bc424f8032264a0cfc019033d089600c8696840300642c041fd80320da20dbc019070d06be00c898a831f00644c4413b80321172094c0191305041600c897e81cf00644be40e580325b0204cc019044901f600c897a80f3006494b4063803225d2030c01912e1017e00c896c80bb00644b3402d803200b202ac01900f1013600c848c8093088c04c4047808e2a3c8d18a7f008e2a3c9b18a810072512453c8a8d08f2134c0248a8d151216cc390866f0ace460c52e990d0bc101260238a8f26c62a04a248a790cce1bbc54193fb103a591a023c72900922a04290804680931ca40238049151a189439588870eb621f493e8883106e202c36c84070a3e0024541870309ae337442896450b6616fc29a86ff01ca0f1c38081048093476c52086250cce5894bce936314f20c8c01c978329022972023ca8f0e3622bc4598667280e2a2402393811519011e312872b110620dc44288471086158432285b32e365d8436b97f5306e0074073867902660efcbad884d0f3208a40c781b6803b19142d9856d2bd619e200dc019079247cc0fe838504010066023804d0032006c21688c10036006402a401b8092006c29380490012310c46e805d003a230202ec01b0092006402e804d008e1da4333842502510176024800900be310c46e801d1182199c02e401d8036233400e88e500320134183405f80360124293405d80ba012400d8019084a145202ec01b0092007447288cd003219fc01c84408093006c00c801d00be017403080630092239444c88cd11ea310c21388dd11a6230404f88b900fa0d42024c04911822314469801d11ca191c00d88cd027656b445e413b8036233400e88e50032234caf688f1009a011cb9889cf11d223742d989268093006c39e84070a59006e00e805f00ba0134024806100c6006c472813b11ea06bc460824f098a0ddc46988c5260a208444a98e3234623a2127d31b00362e3c0d788c1003201340238dc718e106be00d8019087504ee00e88e50036006402f805d00c2018c621851d035e304421388dd11d223042d9824e8037017c00d810702764c6c49844058a5213121bbc8f10c4a017c02e806100c6147428d88f511a6))))) (q (q (q (ReplayFast.packedGroup 6 0x40e40178ff9024203740a89135007e14bc02c9131074a44ec080829b02f61bd441684e480b71df40344059a27600bc14f803f0a5e030c05e805b225e0eb40a89135023a40e40178ff901ba04840208ee501ae2ce4236863307aa016424d84d527d20e2cbab842322560d2c32c836b170e0d8429f80550fa2050c3bd910d02020764984820d21ed016601f852f00b644bc59c80d7017a054489a811d207200bc7fc80dd0242010402c80b1322e44340ec81dd21ee1a2c89e405b818600fc2978151226a047481c802f1ff2037409080410736127c89d80bd0162033406b805b225604441ea84330a761f5c14d881302f61bd4272411181ae49ec23640cd805e0a7a05ec43702a244d40178ff93112123c89c83e7017a0dc2061c0351f32054489a811d207200bc7fc8407019a030c42e912e816300c46b986f5016103360a89135073644bc061c419227500d601a913a80b70ecc0664035807e054401a912f00b64ce4043c0c3010e587c0ab925300324e82061c11d005e3b94837895701863d52066c1c9048e050c02a405b82a244d408e90390a5e00bc77284212a6603347aa83b30776622402d4035806a00fa061c02f02ca3fe201ac151006a054c99c403f82a244d4017811d20723b94089913b093e44bc061803f0222054e0178ff92e12222c1b14035805e0a7cba78547075a00d2061c151226a047481c849f225e44ec24d83a50742054a01fc02f1ff2047481c81210226030c7cc849b02a244ec0cb803f221a0a9485a9135093e44bc01880411dca002415885471bda1d8406796e70426190410880a110f247cc0ec8d9127d213a486d83552fbe1accc524197805e39341fe8008807f054489a811d2072044c24f912f227600bc7fc81210062050c00482b10a8e1d8489880cf067207c4893833d227a028433b81db007d044e0a89135023a40e40178ff901ba01645ec805902a244d408e9039005e3fe406e9139105e0bcc619405982a244d408e9039005e3fe406e812100b20e941d083a907360d3c898912b227a44bc14f8425221a065c08987850efe1f0c3bb824d2612320426d82e6849b5b1460783e70ec1065e08e90391dca0b2c0cb90da82a7093489840c382a244d408e9039093e44bc24d802f3112134c0a980c31615054e0a9913a82a30544159802f1c9a0bce158913a85670d340a841c1859611ca0a8c1512272055c08a851282a300bc7fc906f02a2057c8484151a0de00bc7fc814518fa37e2088c78d038102c6018929302f61de4b7d400b8732002a04ac3f30a26037c362817a806b41bc0178ff91dca0bcc6f6402f806a00bc89880d702a100be1598035083641bc21480b101aa032406780a11f323d54017843b226a0e942598407081644bc9f4912b02221dfc3b5809482230acc20d906f085202c401a80d5014203247cc80cf1eaa00bc21d9135074a12cc2038071081644bc1c5802b023a40e403780e100d204447948cfd044e06fc86d4111806a10a40678f550566106c83780b101aa02840648f99005e10ec89a83a50966101c205912f27d244ac1ec807107160d2c89d876f0fa604441a984d1001112ce08e903901c2545c3b787812ea65af40ed81cd225e125e89e8473a3da436a21dc2b3006a44e42a58c2282a3054489c4429a27200d40a8c1512275106e89c803501d246b4159913b2e0a27f21f5c54d26bd0ace89d803506a60fac89784bf006a04f477282b302190fae08e841b06e61d0421443538a8244e2126c3532255054e158913881270f542884035812644d489d9091023a40e4020824d01d2597cbfe910d087614bc1fe855b1cbe393c04083eb02a644ac43280350742084c3c780a088770934b2f80df085344e41f9d4ef0a2509360498ee502c244e401e824d17565ecc1f9424da27200f499c8008812744ec848811d207201047728141021a041cb59809322720a6c014802102c212cc418853d049a5a74b4184f9227a316489586f50f2e02ec01a8d492219106e89d8ee50966024a061d3e924324634a9b96331d4502ee05d80c31ea9047608e913a86c737e483742f385e637e21a6c54b227104761a680ef02390d3608e8c151ff241bc6f68df9019e2462123d10d03aa091c85a411d982a24c46ac8e12817b473c28c405b824e127c895913d073a00bc02080bd21ee10a41b1811d0faa1f443ef834d1226162c2c685b7080e436c20d805a8853010489e912b093e049c05e90f7099e0e7401784290fbe204427298a50b7a1d5c05d833d212110a605e90f7073a00bc1a689130b1616342d685b1080e436c6b9841bad5a02cc7cc40bd873a00bc05e81db0ebe1d5c6b987d70fbe0d8c2d6834c8187030c05a913922625a147cc4247a21a3b940e781d903ba436c87b913d048e00a4aa543e987f22ff21d7c3af0a8a12c450843db852a06e21a7c39b074244bc1a7912a87870bb45f681b8832f0d3c20d83e92d92166c0cb93370a7d01e60f7807886bf152c6a1435d827a4814a4086e913690d6e37680df05e210ec38942e588d6107c44f41d78e221c4c0f584f70292017c1a441d38c46238205fc1db1ae502462a6803c802b15bc05f8015012227dc0eb81d302f652620e9c0bf002a636c92180bf002a11840bb8091167627dc0ab81d31f860ac47e241d782ae007c8d185130a460d6c83d41d395ca03fc69a8b5517b5) (ReplayFast.packedGroup 6 0x35419e833b011e09bc0868035022203bca1c802101e2029c18990d320c63e4c17e82371485044619d833d011e09bc0868110817b511c37480bd0b2504461699032821b0b8c0028209257636c41a3410786de1abc35b80bd86a21c42047c26f0052023c1518034811f0b1c164833d0676023c4838209134e0b8c53b94e301de40a2047c33d067602f419289a1257628fc002808e817b0cf419d8a5f03c2023e09c8de8805300a400b80d5123901f66e18fb880530cec0148ffe80cb473c8d182c1032d00a67dc833d1b85005e19d833d01aa06041378029002e019410582b10e6e082417191bb01de00d4086849914ba0c845a58c4b01fe3fec7b682371fc9019600b82b1030200a4086826f067a0cec01a807d00ca0e0c48592bb29f200140ab8d5508022ea4547407d802e0ac419d914280cb468c08889a8802f060413780d5067a0cec00b91a3292609e40a4805d10de1c5c1b794f912aa173ca0f800500ca27848918cfb168210bc62d4065819a451200bc017230900ae1a8807d0aa1005e19d854b00ca023c015801724ee041a00bc02b011e01942a5833b002e55e43a38106802f00ac04780650a9600a4137833d067602f4083896f25764a34002803f28a608c45888016820f0604014810d04de0cf419d89a902a606ec53940bd8a96060408681111352054c92e8a72805708540f3808f030200a4086826f067600ac48580bd2872009c49d8213020d02f619d890b04de550c2a58ecf234202f2015c26f03ce023c03280d5067600aca7b80a712de4b3c011893b023900ae047818100520434137833b039e4e7c0158111042626a4718402b811e073c01594f904de550c19d80bd12de4aec93b8112817b023c032854b005209bc19e833b0179073e0f3826f011e0cec49d827f039e1a9c3a7811c839f00a40f3808f00ca15340c080d52dde0eac21681c10069046e04082e8811f0cec8dd833b00ca082404782990d5e0604014830f022a145c0aa808100be4f1ca96408f8676507a032c54b0302035419d81ef12aa019436086b52646046c243831280cb07bc0a480d50302255403c802904de0cec04785cb023608248dd941f037e06ac35b82990b4e019445b80810059046e137808f06764aec08d408f81aa07bc0c089550a9609bc19d81cf011e53e407792030626046a047c035039e152c06a81ef03022554137854d067609fc2f081f7239e023c262802908ce07720fbc1cf04de001406a81ef030225542a6833b0bc207dc047c7270412082c8dd941f03fe10b414c866d077e023c31d41f784de0cf419d89a91371030e061903c839f09bc00280d503de06044aa80790a961534014810d0a5e0cf419d896f1216525440c92770e9e1d4494694f90bc21a9c3218c7b2866084c67681c1039d07766158bb0839f33ec4f08a8b0bfa314c62b8c3703ee30820e0cc71192102f601f8383017a06ee88891410df2451a0cbc15314e505c61898299287105960ab8dec82a70a9c4c34121a0e6059c7ff411190320ac4bc84107807e0e0c080cf5902e23ffa058c38313fd00a60c0833d02025ecc13f8029067651b4088833d04de060406a8263023602c408383db03ce017438b85a9228a0d1c06682690c0a391a08ec9a91c761eac5ba8eab098d046e4d4914480530ceca368111067a04e413781e1030225bc485874f2576524c93b8819251a1adc15d81070052044e1c9811b0a961eac0c3811313c1046e4f687ab030e3b14089c31f09c5044619e826f03c2037c19d82b10a8a1cec088946d0226047408d890b0b264aec3d581871d8a0c7c13f84e28237078408d411d8562016a08dc0df0e76016c76280cd2285044e19d811128da037c158873b0a8a0cf409c826f03c2044c4f68379290e296c5208a5314b229544a781ba8227164c4f6411185620cf40c0953f056e084c3b04101aa7e241c0ab40cd868e391c6d8831f14f102f605e83d31371030e16590e0817b321418f8c28817713d42ec87168167447492e8d6714e502c66818d870552017200dc6410035021e08b811b090a03c4484407b94be100431a827f23b22a8453c82890dca202454d405b805e3c7c3c6402f805e41f202cc9f915f900be2268f6502d200ba020c98d160100d601a803f0176424201fc0351dca021c7cc80b9016602dc8988f5521ee44ec2a3913908d61a141724035807e054402c933900824434297833d014244d405884d1006a3e6408e9039005e3fe406e8f0706723d54893807b04662fa40344041805e05440589889007e44d4268805922620e9408e90391ff20374090803100820b64123805b0ead02c60a89135007e0164898913b074a14bc08e9039005e3fe406e8121008202c424d849f09ae44bc05e8101053605ec066910d0e2e030c0e08248819b00fc0a88059267214bc08e9039005e3fe406e8121017a040414d913b02f602c424d833913cd030e0a882d9039e076438b90db21ee09bc1c740bd82a244d408e90390162127c897849b00b244c489d83a5005e3fe4090803100823b943bc9293017a443415281cf03b2077485a90db21ee44f40c8859b19160fec10a85e3047a14fa05ec11d207201040178ff9006204840a8913500b244c41d28779252602c424f912f093600fc99c833d0142076c0e684968163054489a811d207200bc7fc80dd0162016c3ba40b1823a)) (q (ReplayFast.packedGroup 6 0x3c148dd80292d2e00d4021c04f046100b68d18f0480530ce400181e903c60fa2013c003067200960fd82210c0e0e9a00cc11303fe007c00c8025019e5b44b7380270412503c0788f0d1a1a0132013c11303fe007c00c8025019e5b4419c871703d60c2c50a91a9065a550c393878d24a65e8caa58901035617640728149023e0fcc06b4025862a0c5c19c836e8033007c08981ff0e4e006494183152ff60c5cb4b83390d5e1adc14c8115136a50e40128029005a550c013402daff6009c0f280b28053044c01281ff00320c5c14c9439022a0c5419c92832d2e55f40df80278a2e3b72012c01f03fe006418b86b7053250e416697fb0e4e1abc4da86c1062a0ce4abe92830226190404b83bf2f4a00b4907802503560d941e5859f076216542f480492ac1009603981eb2d2e3b741f596ed00e9006608980cf03fe5b44012802700ee01cc0f581df034631f48d681130e4e1e34b73808101de007c06781ff24a60064188832f022602040aa80f724a654c432081ff2da21c9c078803501420cb404c844f2e0e00a477d88db0cda4b241e8815d008502662a8846f00eb0e8c03a40278226033c0ff96d1004a5b9c32087270f1a03bc00f80f1065a550c50a89070132009c49d81ab1a4a35340a4839506ce01d601a80a11df600a4021d11d21de01d402140299f423e4c7d380291ee2123c1518bae81af028477d90ed22ae45fc7618faa813353c4089402582860ce40f4940f05f1007e08980cf03fe007c01283392376503c64f96d0804b051408980cf03fe0094488888d2da20084084835f1bd900960a28113019e07fc39380252ff60c5c1af86af0d6e268c6f6402581e2044cb73814518fa0094a9880cf06be035c196954301de04aa012c1eb0131007e0a28113019e07fc0128311062e4e8419c80ef2dce5b4463e80d706be007caa1805d03d604ae3c88a8b208e43ac1659118804b044c06781ff004a1c340268339076a46ec0ca96d0804b1adc3578145099e044c06781ff0e4e085409584ed09ea153c0eb8711070e1e34bd2888d0b52368c32080252f2e3234057412b8256044a10ad1a30a96144a089c1ff1be2044c28b9184841b0c8401a40eba3de4e8c075831281af035c6e0420b8c4e2a82100c6190c1e0e1421541f98a8a46120fbd185022a14c40ab90152102059c01a41ef80061a520f3c37900760bdc17a81e702525ba40f041e785ee04a414141e1807a156a0eec37d0aad073e378960883770f2428841b184ca099c94940498c6601220c9c6e903f105d64128b2904e62cb436a862f24262b449448edf032e05d4267856f03260f14571847b1836623453a8323240e391a0cbc1810306000c1e6869483272c048e78af88313166415a93a282ff045456b815708b241f20aece0f22aa0e5c8b040bd85e209fc1a480f102ba0de403d8227066a241c148813d062e4d7c76f407b80f60f5405e818906f24c2c19c827f0c6a389cbe482810442035c0c98d430b2501ee05e83790cb62274374827f234605fc5538a930c661a4c06b8d4328f601ea0c4c65b04fe2fac05e837926160ce413f86950e2e3844ae39363142105fe0bf81f5017a0de498583230cb60804374827f234606245478a7b150e18cc314869301ae350ca3d8731051629720c4c17f03ea4c2c191820123460a340c48abd14622ad20c4c0bd06f207d498583230dd2196c10091db04fe468c3198beb0d264764c7480d71a860624a3d819715c62c7c53a81b506360c120cbc28d0e62515c3148af882ff4c2c19191db23462964520828d28ae293205ec17f0cb609fc1a48e271a3602f40c2c0d3060d05fe13f82f7069101ee44e807b152d05ce3578bdc82e31c941ae41538e42218a09bc125054902f617880bc825f570426541218de21a7208ec6e50361044e3938ebe82230ac4289410d85621452083c65b194d012e038804a82030034af040918a920242036d4cf24d207941c4800d0cc610d412981bf0de64c8c03696b081e30d04001834281b7142c2cb40d5881221ba066c71d0fd1030e18f8996817b09fc73640a7863605ca047c71f091100fe097817e805313ec7c94017802a2c62001c0a7002e0cf419d8003292a02f4047817a8007055c0538017067603540c28189007e00a4a7180cd0006030a066c33b014e4aec01f8029067a0adc15d86b72596084c0d48a8b13ae16ac68b40c3951e297418e8a78814f00fc00b80d50676062405380c304de03340ab81208187029c06a8017031200fc014833d0676241c137941f2376041c06d9145018632241908bba8187269c1908a8e814f045406a801703125ecc8d1803f00520cec137827f151626a424881212dce0402047c33b281d00a6014813d002e530a032c3e3137100a619e833b011e00a41048065137209bc171406581de05c2014c26f011e00a400b80d5067a0cec05391cf234606146a181372342037c13f981d037601945398dbf19f5000e19d88192346005cbd98002814f023c19e833b222200d40478029067a0cec053810d0546297a053c029014e023c19d828d01e2030c0d681108187030c077816720e50446151826302ce4b9c18f87cb04fe31dc60b40f1811e0cf419d810c814f023c19e833b1486029c0788035046204360f08139018503c601a91a300520a8c8d080df14e6053459a40a7811e0cf419d9110811f) (q (ReplayFast.packedGroup 6 0x2b8c9828821112a62d43708a8e825f062c93483890a36056a095d595110a211c3fb8625087e57dc8e9869f108104a60098b0116062a6c5f98a82824b11249b0411f8abe08d2071c65103ea089c17d871b151609a446f88e314e20a340da86e5063a531c16b81d1083a1f2c3e4812503b21e9c421946f04764a9c06c80e3016e12841ce938c822b10fc3e3408d883e0232089c71d2316510c3b3410f94e6120453240f781ca2a2a015c5570aa238d4737814500550126344936500925c0a072caa3029a2b7a003c0071652030c072817b01ee030c072817b000e2ca43128b2b006a0c7c552940f06462dd4a5640e5800e2ca40728b2b02132dd492b40e58e4a001c594862501ca0cc413787e103f60c02072ca8d14ae0f74552942f065e507c5399571245e0c8458e816b21b1030e0728a730212030c59597b3165251945468b792c26223c3ac846328262c52084caa501ca29ccbd980ef1651039614d80c3165601cc57f40c395fe1c7c0038b290c4a042453995910642220c43e927d01860394a038b1d151a539c245847d15e1039628e80e481872ca457f80c3154904260038b2901ef50bc55280ef863e00d2072caf10a3e111c56740ab8eda4af4b0e409381de555c28340858b5216e449b8a868037144c009c1152f66001c00984bb0daa468c00d8a79051215a4047885e8037004c003830300261cf48d184c0802b27345a8832b183d004e00d80152ba6004cbd9853102ae24c200dd5d3002a1504bd981f6802b005404995d2802b004c00a97b3003602148e78a9e810b001c8d180ab029a05fc28680848157468c54386cb270e02160ab811307c1006e00d91cf1925006ebd991cf01562f4200ac0130036021464c8cc9002a039466d960701ed005643b801481cb004c664871f000e333c07b8cb3186611ecc3380e481ef00546644085952615bc00391a32b5603dc921817b280e4db4550401b8026468c00d80850212043c2868157022641f2087d5ab0ade001c8d1817b280e17840ab810f0b72420c089c14f10bd043ea038a8b00b205346a585ad20fd0426bd98a6101570c6c01a40858ade001c8d196070c62196c13f812f0d1e235c1dd80f7155e0a74055817b09ae501c2f380851ad629ec53082dd222903deb0391a3248605ec130401b8036581c00a8b028037006c00991a319dd006e00991a3003628da072c5b9269254745dc886d050e06743ff9831057d006e8d180e5002a037c9c38d4d07e2188c00385b90c7a157c0098723029e03dc62686db02122dfc3b692dd0f961f246a789251006104c14a86630d6e006a084c1fb04de2ff4a5e885b0d8606746528643092903de003814d152103968d18a2715ad001e8d180e52b560454921817b02ae001c2578a7281cb04546ce80e5234609ec8d18caf2ba6001c0ab82b114e614c407f8fc481cb00d48d1831b2f6629ca024c65f0091035e8a182331f5502ce27685068137146c1c48483313e1314ac285528087026c280803703c2010c6748d4c808700dc04d827f1dbe14040f096070e4e35342ea80430a1d026e13f8e110a020a4401b8edf062e1a54b0380df0e4e5acc15d81472dd25d7c08782bd0136110428b8175026902c62ea8008813305bc84e405585de0bb402a4037806e02c405980df07e6398a01bc0b1016600dc04c802d805a141a01bc0370a4d02ce0588291065e586c07885f92c460bbc1ac805508aa1492058c1cf016211a422d84652c0e14a427e40b1852207fc18b80b105da0f0cbbc8906816302c414881ff062e4d2c04c812900aa0eb422a840481630bbc483813d25a10266148809923520a4404c82bb028e0afc0f4824e8133050404c824f052254441e1409bab82140a04cd5110a01020e0ed81cd21e101fe60a8da880e701cc03f8157000e29cc83e8531095a2b8203fc11516521cf45ba93ff15c101ce539873d02f601cc59483211ba6518c91c875d25422b3c43e8af1163a040423b8b751b2d01ce08a8157000e4202037c7b73105009e0a1802680cb000c0504049840e096c12a825c8053013c0328a40804f0ce4013811b0051010e1ab836c805b000c00c40298052009c19c800302ae08245f04027804e033c7838029005a010c212836903e201243c6807f2dae54cc6d6820107de3472024c0270052039419c8003009201bc3d7807280df000c19c808304ae00b48dd806f0069020e01380cf008600a407280031d9a0be42e796348093009c067804303e200a4212802d01ca0ce48dd8f070006084402482c103221ec410c85cb2f7a167412e860f031200d46f685410381012601683392376000c024803504ae01be1c1822f0461012619c8027019e010c1b4842500520394783804929265e742ec82b10c2206ac0118d1c809300a417c4043805a009c02180291e0e000c0248339237601ba03ac2572eaa0962016c029239e00b2037c0352c6e01ba039d79d11cd01bea298dcd02ce26aa024c0cf07d604ec04d8021021237b2021c0271e0e000c02186952a6204a40f497c88087009c78383790ea500b60138f07019e490c0248d2b0135009e01482f9004e00b419c80032c6e00d451491bb2f3a02c2014c04300de07a4a2580290093000c391802d2486020c04d4043806a078ca2581e900de0ce412f894d00065b9cb68878d248607fc0fd804280530bd40f183390006) (ReplayFast.packedGroup 6 0x34ca07802681a7000c4858d7125765e4c0e3802880ff046c485803900fe078415880031bda05c406d407f921600e42a3818d12164aecbab80d312de08fc0ae8547056214bc03f917f20fa41246c781271c9106460938ad4831b242c01c818d007a39320c6c90b007200f450a8e5e80e701cca7b803c83174ee48cb93b6804300841c0415f868a587c027412f89ae001c696409b825e026a032d8f7126e3a34521402b80ca057c2768ae509de133c28d800d1642062c595813d16065d84593865d08f6146c2ab802b033207f40de8abf04a22c620c5c4ed1656146c0068b21027a133c2a5976108822c9a032c06515a5057e2a18b0303162b4c2a7854909da04f457284ef099e11ec0af8b271b4211a41278abf05a22c6431783cd057229dc06f8e0482bf11ecaca909b110621f4400927d0926057cbfc418b89da2cac09e84cf001a115c5909761164d061e0c381832389062617880f0830f0d7c0fc8d42830b002c8c2418181a60ee402640418cb611c2009c013008100ce009803282ff004c3d5417780261ac20bac01304d905ae0098a1a82cf004c5d2411180260442086c01302190596009984e82b7004c579414f80262b420a6c01314b1051e0098a8e8287004c594414180262c0209fc01315c504f60098b2c8277004c553413980262c7a09ac013164904b60098a748253004c55e412380262c5a087c13f15f503b60098516810f04f42ed94c33165015e0c69851030a54aa010c10f1402180c28e940726c65704378872500060cbc0c08339264612f4076812300423b3ca878a2f057604a402b4021802614749b19407021e0ce437881812646048c9048a01097a5d94a458183065e000c30995c12872021c09c80210da2015c446857b025300d4009815728a60c8402089aa82471c6438b967f2871043e2a5854f0de21c9419780ed02c9015e0878a7300ae04a409193631779048e009810f14e6048c6a6812d18662f2c5d686db026a2f1c02b8129027618a45e28bb32bea10dc13f82728277004c087812d179661ec5d9413580262f2c31295f106fe21fc5de412394e6015c094890b00ce048a096c10f177d015e539812d00ae2eba096c01314e604d45e586d5025904d60098a730daa12a4096d3ff176504a65988bcc81b7036c09180c31645048e00980db02462b8c56f871b0c4a04a4500936326f6190c3308ac114922b742d9848b152e29fc56b83c513a904a6009812315aa036c56f8ae30c4a04a428f8ad72c022b02094c01315aa2b8ca0384388247028406d8123024e04a4a4b8186825304b4093937b26c6501c245812901fa213c4f68625168a5654b8d888504523332096caef091603da093c0130a5e14746878ae715de3464579412389a6036c09394070252048c07b976101f904a600994970f55049e06d82b109a6126c09180f7007245fa091c4d309360cbc95d896f292e0ac48bf82ad093645fc01c839118fe2c6a06dc0130246036c3d541238cb6358cae0812315aa2ab49b58ad68247049c094961b024504a632d8d632b820ac40948aaf285a2b9a094c4d30db245fc2a1869509861a4a091c1270cb6358cae0940701fa061c091821d30364dc42d488850d2a1a3c421937908ae18bc4f6884f04d62a1a093c65b1ac657045788abb26d62bfa06dd61b002657045798ae31652134c32d8d63157a0ac4580917f27c63614708854301b62c5a091c1f3155903f61058a88815f004c28b827f0016155c2a88695032e133c2d48065015d035600983de8167002c27686ed016652940c08183004e4c8c20180d50e2e0ec408b85d1276501a600983f680cb0194485832f0026002c03295c102ae420402080590c4a01a40a780e1b0f62a5a034c013008203bc54d40658026002c0328157210201044fb8069016b2a6c18f812880d3004c0208dd308020c7ca528aa51a222a5a032c013080e002c0348065230a03843588cf501fa2c8c05a8ade81fb09fc00c844081c32b940098b2d260a31744108b19110e518c2318a768127118c589406580261bb427686f500d21c9c005849b0a5e141c8c291810122145c8bb80ed07aa0e9480a812d09ce205c03280c5102a19d40498cf530f62b92049c013025a00c44778ae3036203fc52c946514e901a600987270016126c2978b0300d2038427686ed0a0e46148c080910a2e2b5c8bb80ed074a456480a83f501fa38ac41780932095038657f8069160502d6688806880e74d94a7b855a80a3325c72e400b8026002c0ab851d0a3601445808b03158a194c0348aff00762bf4312872b10fa462c39f86e1150501a60098b01087a3184190888f14d21d64231805ba8262be2028c00b02ae052c09a851d0a36206c028924b1b76208444394632826016c2318a7114c600ec630807280b7146c5898ac90076318458a405195a60f142848821110e518ca098a77005f118c58c400b802604ec28e851b07de126c297907d00b63eac824811901c200bc0348545001645fc02888cf11e622fc7248d11105d01a6009849b07de04ec824907d01c2016c7d5852f213602d4b2b81231bed002e83e80e11e3e126c29785470a8a033c8b9917f01720e94034812717b21e0c9c6800b0392459425f80ed313206041d540ed802605dcabd80df01d900be00983ef005d04ee00983ef182a37b209ac0131602146c568851d165a)))) (q (q (ReplayFast.packedGroup 6 0x1c9c00786ed08a613cc278812d027e03c438580cb32320cac0a68061004e0d12009c00f000a04f409d8147064e03c417a82f70e1a004c11284f1081204d402f96231849004e0128013029a003c078870d05b204ec0a3828d000a04f419386e1316222443de82d5035a01a4751852b2289009607882f1001e0bd40138e6700b9004e00780f10e1a0bdc178813b000a04f40a3832700ae09bc012813503023092007c005027a004c08b800f0072004a007c013000a04f40a3832702760364195814d00da0c8c00780c72742081417b82f50dda1abc36082970e1e13241d8895500c21e4c03a80aa80db004c0078005027a01b408095e9028e0c9c195813b029a4e840e1852713e9031e104963480db004c002813d018e0dbc0368146822f051c193813a8203051c1b78013000a04f4036c327065601b409d40c78026003c09c82f105ea0bdc0968027028e056c002813d0e3a07841c2811b1d6204fa036d3a10299004e0a38005027a003c09c80c70e2e16a4036815b24d6224c42192a7002604b40b2828d01ef225c0a04013801e04e4036815b000a04f493588910e3a0a24009406d800a04f400781390c9a1b74a41812d027e0a249188005027a1b742b0806d1121031e002813d001e04e436e856105e204b414480c7000a04f4007926b0271004ec2d813e801f001409e8147027e004c09d8327001d03660a38005027a0c8c195818b040a0532009c6eb00261c3c09f86af283e0c8c007c00f0dd6004c38786c70246157ca43812d028e0a24002813d0dc21c5c16c871d176e1eec44881ad24664bf409a4013a90e04b4002813d0b9a172409a81230abe051c3708289002648cc063c891027e01b649981408027004c0a385cf0ba2001409e832306560534332806d05ee0134030922d018e02ae064833e80db004c01cc32306de507a009d487025a04ec14585c90246173409a8005027a1c740a386e1064e48cc44884b9027e003e23d8140800b00e44218005026a003c0a6864b028e004c036813900d21b94c7397810b2203640a181230b520dcc37486c70e225134712406da80e004e03680130156198407b979d0a4205040ad8005026a00240a1822d02520ca40bf40ab8026051c03680090072210c0028135001e0534325813900d21b94c7397810b22050c09185a92f3a064c33384cf023604fc2e381408027003c197813b028e0534009876d0f9a20840a098eb2c8e046c9b1815a80270cbc009406d8072210c007814d01fa04ec0a3806d2b7656fc08d815b02820f1400980aa80db051c0028135001e0534325813900d21b94c7397810b22050c09185a90216064a006c52f02020e24006806d090a131408b81bb079250e41994039828200e409d881f023e04a49a0814b02f9047e0a080390276207c19783292376272c08d403985f61f2c007814d00261db40a3400f801e0cc4011400f801e4dbc0ad400f828200e45ef94b7001e476c0bd40398276003c09691db02861b642e1400f8012001409a849b007251940098157290204bc83c4005829e0014007814c800b05740ad81470dce57f409d828d028211f40a781590a4a1c7c004872500f6050c26b80050246157c08f86a50252203c319944f09460dcc4c740058c5e001422e8c6a800b57f409d8147064a089c0a7815902ba14940ad8141027201a4328817100ce00148704171a6324c0409485a926b6243c765415d828257f409d81590a42046c0a386f125960c8c528814d03ea27441844159abfa055c0099080829f57f4ae0815b028211f4011865b0276004c1988077028e05346b1876d0b6a04a2093c07701b50486ac895a5282629dc18f8b1908c62aa208dc14f0242046c569959510fa462c9208a7c8237053c0908ac12b2a220c08d832f14fa012407b86131596481c2b086e50d7e24cc562412195822b3408d814f2bfa2b4c53e86e127fe2b1208dca95029e29f4427811b15a6476c03d86e9148e2b341f29595063a2214531884305e20aaca4089eb0b52283495381211595046e53e814f166e2a52087c3310cd2012207ec32f004503e653f8ac10dc262d444787591ba603e4190941314ca118c56d40f9958229fc37098b50c2e2a5a07bc6610091035e65994a3183d034ec0480c3a42a1cba054c847108619bc33382450a42087c550801d8dae007204fc5af26e10226c0689052fa501de033802280e71d64397407180e22bb46ff8ac280e301c453e849d159501c626b86252c024f3457d4049804603e43a84029800e2c8a011c07700524ddc95d896f0e4a09dc038873900e6151c024970302b20fe4011963480ef00a4c258bdf26ee0ac4334979d2576242c4b7885f032203f442783c501b6000c03b807f81ee2c8a03bc039000e156c21b840e80e300a433492bb12de01c403b8089190501ce01486692f3a4aec34986cd0d2a07941fc402980524c2c9658bdf01b601cc4f6402980fe00a457e407f80524aec485896f14aa2c6c5668aef1d5220fc1358a8a80e74aec0029277056225bc94682708053242c01c80d30052141c01e807f015100a64b7890b007201cc95d8003013e0824a0794f9038e009c014409f800602844b7890b007201cc95d809f009e06b408d8013021e035cb8d82b12926030a08dd07304663de204fca431496294c52688a3013e291a069c18d12de242c01c807302ae) (ReplayFast.packedGroup 6 0xc34001803104fe141c267894d0066019c19b8323053e384c726890701a25b7c235821708de09e4121864300522dd41ff87a929a248c4008888f0b521d646f29595024500c6001803d1c263564018403d80ce000c01e8527006a0144b5980b12e8e02647b3403d82ae000c19b8067142a00f401a8e5d2d6603a413f8727182a00fc38c84c51ece00a4ba0816f273500fe08681550a520fb4046403d806a3974b598095016100ce01a83370006422c779911b02c605bc8318f512e8e5acc4e981e1001100c600183371882019c13f80351c260a7c4988e4d1de60344a9d83f504260adc01890090ff654548028fdf1faa31e408c839f054207546978a7714e23a44096403182da4254151901d210a39e48498a77025a0e7c004878d03aa037401881191efe02e409b94032719005600a803301a90056077803304c6005451b8cdf0c4a565413788851486211c325867b0b5216e4c2b4015806600d400a80df04c600fc5918c2704f209bc13e8167076e1954938873311262244447804d0f4e1d64320872b282600f42f98cd1041e025c11c85832ae65ed49e8962b035a01e465c80e7078e066c08181b6807f098c3239595247e21f48c5826f148649c40428c28802b00cc65980d704de005201ec0330006397c7098161006a3054bfe96b302221fc40dc803d2a1e00fc41e8d4d063e07142218587197500ce3fa886507b60cdca36401b80361ba401198be80371cf4002930b0dd21d34333804b00362a8c31280278236038454d401b8dd2612c98592bb0e7a006c0028a5516360624071401b80361ba4c25873d000a2934312818914d21e1c541401b804e006c24d86e90e9a199c321873d0dea0624002811b006618941e2843f30f650543f9882910ae103420885330a6e321c07a8045073602dc2678131017d009e01180088037524c25a86e90096055c011801b01e251ec0138dda8097524c02584b50dd21d34309930b2576276c0c586bc80971ba43a686670c264aec0118725240e511ca7183110fb6494c36081550102013c00d80f101d6012cc3f404f8e1e0e34264404b8096060c013805509d6061a025cd6d030e009c1788057028a530c025833905b20174030805f25764d8ca2694f7009d017e4d2805e80c3067ca36944d02bd017e0a294c30d2a133c6128b23164e1954730405d81421a5402e805f184a295202fc0df034a1c9ca3692070522187c25b961f2e9231c408d405d81be1c9495d95ef26c61bc43a6944d095612c4a7b860301060abc2c181cb22f245ac8788fb10816028a02bc14517460ce4101404d95260c7c0ba404b877a05143868502800b001409e403f82d6353201dc039003e1b5491c918527fe002c56a40398a5e19bc13f83790142068484d81e7007e446a012cb2b004a2bc400f95ed15c1009601d8aff165606140488441032e2c54314941324b621f408d918b01364a8458e401f804a050400f80390236012c56a9903024e2b92025c04b004a007c0a08aff15ce4dc44418837100218bc38d86d909a611e4c3180df009a506c534404d9e361374788404b809600e408d80250282007c5759903024e2c62025c01f0072046c012814115fe2b5c9b8981b094e22142d485ad0fda2bb44948659086e18d43464039804a2bfc0a0801f15ae2b9c10e981b0b52092c57c4025803e050457f802508ae026c9b88ad715f6221441c8377272e2be2012c141003e2bfc9b8887d2316046cae08b030daa194c91883232b822c0c08d865326e222141ea80ed1e3e02bc13f8f1b014221a411584171499007e0a08ab1003e636c0128aff16061b54230811b007211042ad84cf084e54c47438c60807311840018d630d2a197c32c85a9149a2bec50b8a82804b2c0c230863315fe009401c811b0a5a4fa479281dd18e2090468094f680732b9c57f86d508c261f42d480390096156c26786fb15ae21ac23c918b0fc6044c2528743059e2a0a025c003263100e6158837d0a962b5c01c856a804b2b9c0128c0717aa0df42a5822315ae00e62698f14804b2b9c5818461023614b49a281dd112220dc01285a903dd00968fb8ad6803f158c5584013863604b2007c00f003e004c14d813f2a0e03fc00d90128027007c0968025029a02f409a80130646003c0a88039015a0024002813d04f209f4204815b027e50840b68a028073007c0968025029a02f409a82f101be00240098323001e000c0a2927b1a864d7c06480cf043606a40918623007216a42b98710807331d45148005027a045408d8431075e230a012c01f0012001409e822702ca004c19181ed0281007e009801f028e0cb409d828d001e13b40ad83230276001407b813c803f003c27a84f700be004c0028335003e00941eb812c804b003c0028147027a053432a84ed02b604fc23c80cd0272051c144800f09da056c09f8479000a04f436f801306461c749188891101612e49f68122803f151400f4013801e004c01c812d004a1c34078403985e21802012c00f027e009414d950732310096009814705f6001409e832b02ca04b4144814d040a003c012945502b6133c02b8039009605cc18c962700fa03fc09f404b800a04f4383804d009604fc09c84791149015e1448005027a056c370871d02364d1409f889108f23ac440584b9094604e44df8122807309d405280f2804b001409e8013028e)) (q (ReplayFast.packedGroup 6 0x9c00486250cc2565400e80290092011c0258505153100a6000801d000a009caca800d00120cc443e927d002a00a453c9647150100a600a80050c4a012c0148a988097001c36d8883106e202c042828f19b900a61ee8a4a803b00340008015000a009c00380090c4a2a6caca8a8315ce220c36d8085106e4f641ee8af931ee2932006c001002a009c0028625001a0074330953506622a6c52683dd1505007600a8007000a00a4087801d150500a600a8005000e0914023801d805228d4526400d800200540028027000e002438d9595110621f441b927d003a4d4c08d96bf048a011c0068daf005300143128a5307ba2a8200ec0010de2001406f800908ee2424149801d0cc254d4198800d2c5e046c1b98a32803b037c00084771212001401380072b2a22140048029003a011a014c0050236043c6ff812b14a500764238843002a001c00286250cce14841228105015200741ee8a528003001401380070012189400c871b152223dc479860d16ea565444288831086211c41b80290936012c59084ff1b665c6c6ff98372ec2185408e8679036604cc16184df088a0004a62847f0ebd012e0138019152200143068b750052565431286f3009622ec23b880d0a0a2aa2025c02700322a44002860d16ea00a431280df050e0a34554818f02965b1c5724029800e00240029595110620dc405801915ea021423e8cdd08960b142524027804e0aac00c802915522bd40028031824221f493e9647160500a6013972101f60aac00c8af500120014572959527de53ea013c0050c4a00a4018801526c6009a018c0290dda001431280df00322aa4148806302962b94b638b0280531bb400480050c4a00a4a40936313d6133c08d85a90f3d00a6002801915222c0c146981502420c7c43e927d238651a200cc029000a0064018804b15362a0ca32872f0fd62932025c00900620064014800500e61cbc447887d0d9e49f4191924b029651b453c9471152d00c60028031166e2a0a018c01901a6001200cc005063e00a40028031009e012c53c86e100322a7c314923924ae52b454c83230101012e0278029000a51940298a410dc2012a029c0290062013c002807f285636ea027c0290062001454d8a8328ca293493889f100fd00c601480050e7a00c454d8a830c1a2bfca32803700da2934938888f0eb2013c57d805d00b5013e0029465149a49c414888ed08c62be2018c0290e7a2dd4002803100975feca07814b064651aa018c0050e7a2dd49ff8a96805300141068a6900521cf45b78005147e19549fe8a64805300a40028031080100a60028a5d00522cdc52f4029806228fc0028a5d29fe49c2007d8df15010016002800f02fd001617d8005028e1b84027812900a6003c0a18061112220dc09f804b025a00a40b2404b85ba5dfc65f85a900f100a60a3804f0252014c03088931086003c0a1803f00da00dc23181232f3604e4025802880c300fc00286e124e2053414298b50235014e0078143000a0bec0a386e100a604b41488165065653b40e984630245014e09f800f0286051c00282dd00c2056c02998de80c3001438e8141027e11ec0a38061001e050c51c8139009e04a49fa817680c3050400281470dc201840968289011e04fa030c005028e00240a082fb02ca0cacbfd814b0e8a04fa027c04f250605040a38005029a26f409f404f829600c400281470dc20534195800506f6050201dc06d009e0182006c66f0019000e01d8002807300e40014087ae76000a00fc01f00050216337812e8083010400140438086000a041c087000500de01b800281030d6c001407b80f6000a03fc0bd000501f6083800280f326540014075a5a2000a036c27f000501ae035800280d33b7c00140678aba000a032cbeb000501866b1800280bf5684001405d98a2000a02cc1af0005015e635800280ab484c0014051a632000a027c65d0005013632d80028097196400140458c6a000a01fc633000500f631780028067117c00140298d26000a012c68f0005008e34a8002802b005407e942f02f6525a009c01300510086010802280370f1418f80c32ed5000e0018ade803301947578aa08007000c593813515161b849ff8afc80070064297813511c6237c545801b0236199c0018b2300fe30cc36d832f2a6a2bf4577936b27564e3c414886d0249000e00d811b0cce04d400c91db2f3a589452a93630646000c5518afd15de4eacbb78179015a29c200dca8b026a101c0878a55004a2c8c00d832f15460c7c1f24025880e2a2c00c852f026a1bd461980e5065e0124309920714e21ea43d9886d06421ed43c4401180220d2200cc009003201fc545803314e203fc09a8aa3063e009457784ed0016141c02c8179014d009609a8a3b004900ce09a8aa3063e5294577818915160c8cc234025b08e2c9c191802280330024012848d151603f4593813514e20c8407f803114aa0cac0ff86c91fea3fc40d0845100060062018c72708e9009600480fd026a2c8c0128a7106421cbc44187b731062a2a012cb27026a51943e2888f0eb2504c0494015865e006a006c5210019004e0128142802303c4001c0350006004449881610062005410786c90802004c09d4031800600441098160802b0cdc0dc86bb04fe019c4a38014802300c401a800300220ac402840118062000c28396b302ae) (q (ReplayFast.packedGroup 5 0x22457a802b0015001e0008005007218940038011001e5294178841500322b945548af516421cac23c85611106054c54840198002003ca52801d002300040038011001f003c002820d0031004617882eb017600440d38148801f000400382ff0165001e003800f000213b4005c00b0059003e00080050072001c246801900365644190887d2316003c370879a800f00040028039000e008c57a80311551008e003801d800a02d400080050072191c47f800515320c7c5f98a808037005c5814019800a29dc5328a672bda29a2003c001294a00340024001800a001c00a8001001b100401a4007800a0064000820d14ed0006003800100da00640068aa928ca00dc52d807f16562dd40048883106e006c16c86fd0b52008a00dc019000e00345548001120e00dc036804300d2020a004c005282600ba003c00d002a0004003806d00ae501c54f807b00120014035941302f2221c3ad943b00cd00360778004800f000403d8015000a00349b1811b000e2a9400d8afe800f00349b1811b002a00140038aa100362bea003c001000e00349b793630236021c002801d0de20054c3c802500be2a7a012c1b500da013400a872501be0f940228041004a23241e783bb20b643b40b4879d1e95007600a80051486006c526400d800e000400a8009000a1c6c006811b021e0074013862d26e20f0471e888515322bb44cd8a4a804f046c087804d00920c8c00e806d0142005439280271532231c4658aed155e292c146803f00ca06d404585a92ac263a47c5947321ca027416f82e106ea1d8a013c04d00da135c0138ab7148a1f041358ab5108600f44398dd70049009e26b804d00da00fc03280410b5210dc019870300b221d43ad853902f201d200ec07b002a00145528af1163a295c135883f233a0c7c979400d800201ec036800500a2003455d8aff285a2b82006c00100da01440038015000a1b6c0068aed15422adc146804b26e100360008007001200342d4807c801b01b40288005001a2abc2f88ab0801b1b6c002806d014218b49b895f1110a220c44384df09ae138442188370eb6231c46592a726d203040628536800f0004026807b00da00240028a89151a003400e8a81000e1c0c08d886d00a21d649b88a7a803b005453c800526c6046c00d8a82801b16a42d68025007a2a1a003c00500f62a34026806d1c7a29ec31b8064800300240028027000e0004006801d0052011c0384029801a009c003801d1b4a0004002800900520214aca8015000e220c41b86fb0b662a84146804b99ba2bea014c0070e4a00143128aed0c8a28d42d98a4b013e043c42d8aae803b00340008015000a) (ReplayFast.packedGroup 3 0x1000600240108005000e005400582ab0019002e0008127000500260038001000601dc08580da800f000c000807700f6036a001c001000e003c00f8009000600ec00540038002001c009800f0006002600080070026003c0368009003e005c02b8b210dae158401e8055023629dc572800515220a2416d400f8012001400080070026003c5728a77152256540378882801f0014003810880170004003800b002500260028001000e004c004800f2b2a21f48c586d52516003e000801f0002002c01d80028017001408d8d1101f1000e000800501da000a004cae50002001c0098e3b052200244418801106e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34252 : (runProg 6 (evenMask 217) (s34252,get4 s34252 0) p34252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h58 h64 h78 h79 h86 h91 h94 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34252 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7147,(R u1 Z4 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4672,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1974,Z5401,Z1974,Z1974⟩,⟨(R u53 Z2736 53),Z6110,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u86 Z1224 86),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u57 Z2102 57),(R Z5504 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2891,Z6370,Z2891,Z2891⟩⟩,⟨⟨Z464,Z4198,(R (R Z7681 u64 64) u128 128),Z464⟩,⟨Z1469,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1469,Z1469⟩,⟨Z2293,Z5704,Z2293,Z2293⟩,⟨(R Z3076 u58 58),Z6654,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u96 Z803 96),Z4417,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1799,(R Z5277 u109 109),Z1799,Z1799⟩,⟨Z2607,(R Z5821 u109 109),Z2607,Z2607⟩,⟨Z3425,Z6957,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7214 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R (R u86 Z1126 86) u94 94),Z4700,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2012,(R Z5422 u91 91),Z2012,Z2012⟩,⟨Z2753,(R (R Z6168 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z303 u15 15),Z3970,Z7495,(R Z303 u15 15)⟩,⟨Z1299,(R (R Z4974 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2204,Z5538,Z2204,Z2204⟩,⟨(R u57 Z2927 57),Z6430,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4250,(R (R Z7737 u46 46) u94 94),(R u4 Z548 4)⟩,⟨(R u14 Z1519 14),(R (R Z5050 u15 15) u79 79),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2444,Z5749,Z2444,Z2444⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6702 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u86 Z895 86),Z4526,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),Z5304,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,Z5842,Z2660,Z2660⟩,⟨Z3505,(R (R Z7015 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R Z7274 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1158,Z1158⟩,⟨Z2040,(R Z5462 u91 91),Z2040,Z2040⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6232 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4080 u15 15) u79 79),(R (R Z7566 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1340 u94 94),(R (R (R Z5002 u15 15) u79 79) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2233,(R Z5560 u109 109),Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4303,(R (R Z7790 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5213 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2484,(R Z5770 u106 106),Z2484,Z2484⟩,⟨(R Z3233 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z966,(R Z4567 u106 106),Z966,Z966⟩,⟨(R u53 Z1874 53),(R Z5332 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,Z5868,Z2684,Z2684⟩,⟨Z3585,Z7062,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R Z7349 u46 46),(R u68 Z162 68)⟩,⟨Z1181,(R (R Z4940 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2070,(R (R Z5483 u91 91) u109 109),Z2070,Z2070⟩,⟨(R u117 Z2843 117),Z6302,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4106 u15 15) u79 79),(R (R Z7604 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1404,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1404,Z1404⟩,⟨Z2261,Z5586,Z2261,Z2261⟩,⟨(R u57 Z3012 57),(R Z6562 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4362 u91 91),(R (R Z7826 u64 64) u128 128),(R u14 Z654 14)⟩,⟨Z1734,(R Z5248 u106 106),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5793 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,(R (R Z6877 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1002 68),Z4609,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R Z5376 u106 106),Z1954,Z1954⟩,⟨Z2713,(R Z6014 u46 46),Z2713,Z2713⟩,⟨Z3644,(R Z7097 u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R (R Z7162 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),Z4680,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1978,Z5405,Z1978,Z1978⟩,⟨(R u117 Z2740 117),Z6126,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R (R Z7433 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R Z5508 u91 91),Z2138,Z2138⟩,⟨Z2901,(R Z6386 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R Z490 u106 106),(R Z4213 u106 106),(R Z7688 u94 94),(R Z490 u106 106)⟩,⟨Z1473,(R (R Z5038 u15 15) u79 79),Z1473,Z1473⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5709 u106 106) u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3092,(R (R Z6670 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z814 1),(R Z4474 u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1808,(R Z5286 u109 109),Z1808,Z1808⟩,⟨Z2611,(R Z5825 u109 109),Z2611,Z2611⟩,⟨Z3451,(R Z6967 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R (R Z7226 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1130,Z4708,Z1130,Z1130⟩,⟨Z2021,(R Z5428 u91 91),Z2021,Z2021⟩,⟨(R u53 Z2758 53),Z6182,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4057 u15 15) u79 79),Z7510,(R Z329 u79 79)⟩,⟨(R Z1311 u58 58),(R (R Z4978 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2215 u47 47),(R (R Z5543 u106 106) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2931 121),Z6442,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4266,(R Z7746 u94 94),(R u4 Z557 4)⟩,⟨Z1568,(R (R Z5054 u15 15) u79 79),Z1568,Z1568⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5755 u106 106),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3158,Z6732,Z3158,Z3158⟩⟩,⟨⟨(R u86 Z908 86),Z4538,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1838 4),Z5311,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z5852,Z2666,Z2666⟩,⟨Z3545,(R (R Z7031 u46 46) u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1163,Z1163⟩,⟨Z2053,(R (R Z5470 u91 91) u106 106),Z2053,Z2053⟩,⟨(R u53 Z2809 53),(R Z6254 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4086 u15 15) u79 79),(R (R Z7577 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1347,(R (R Z5006 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2239,(R Z5565 u109 109),Z2239,Z2239⟩,⟨(R u121 Z2976 121),Z6514,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z595,Z4311,(R Z7799 u46 46),Z595⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5219 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2491,(R Z5778 u106 106),Z2491,Z2491⟩,⟨Z3257,(R Z6796 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z970,(R Z4578 u106 106),Z970,Z970⟩,⟨(R u117 Z1900 117),Z5337,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2694,Z5958,Z2694,Z2694⟩,⟨Z3593,(R (R Z7067 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R (R Z7358 u46 46) u94 94),(R u68 Z166 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z4944 u15 15) u79 79) u109 109),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2076,(R Z5489 u91 91),Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z6318,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4112 u15 15) u79 79),(R (R Z7626 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1419 u32 32),(R (R Z5022 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2268,(R Z5665 u106 106),Z2268,Z2268⟩,⟨(R u121 Z3026 121),(R Z6586 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4367 u91 91),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R Z1760 u106 106),Z5259,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5802,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R (R Z6883 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1010 68),Z4619,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,Z5384,Z1962,Z1962⟩,⟨Z2717,Z6030,Z2717,Z2717⟩,⟨Z3671,(R Z7118 u94 94),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7168 u46 46),(R u65 Z20 65)⟩,⟨(R u86 Z1108 86),Z4686,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2001 u47 47),Z5410,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2744 117),Z6142,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,Z3883,(R (R (R Z7452 u64 64) u94 94) u128 128),Z228⟩,⟨(R u121 Z1268 121),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5525,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2908,Z6402,Z2908,Z2908⟩⟩,⟨⟨(R Z515 u15 15),(R Z4222 u109 109),(R (R Z7704 u64 64) u128 128),(R Z515 u15 15)⟩,⟨(R Z1495 u94 94),(R (R Z5042 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5727 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3100 u128 128),(R (R Z6685 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,(R Z5291 u109 109),Z1816,Z1816⟩,⟨Z2635,(R Z5830 u109 109),Z2635,Z2635⟩,⟨Z3472,(R (R Z6981 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R Z7244 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,Z4719,Z1135,Z1135⟩,⟨Z2027,(R Z5451 u91 91),Z2027,Z2027⟩,⟨(R u117 Z2781 117),Z6206,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,(R (R (R Z4062 u15 15) u79 79) u91 91),(R (R Z7521 u64 64) u128 128),Z334⟩,⟨Z1328,(R (R (R Z4994 u15 15) u79 79) u109 109),Z1328,Z1328⟩,⟨Z2220,(R Z5549 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2935 121),(R Z6454 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4281 u109 109),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1588 96),Z5194,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2472,(R Z5759 u106 106),Z2472,Z2472⟩,⟨(R (R Z3183 u46 46) u58 58),Z6740,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨Z926,Z4551,Z926,Z926⟩,⟨(R u68 Z1854 68),(R Z5318 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z5859,Z2670,Z2670⟩,⟨Z3550,(R (R Z7036 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3809,(R Z7297 u94 94),(R u4 Z151 4)⟩,⟨Z1169,(R (R Z4931 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2059,(R Z5474 u91 91),Z2059,Z2059⟩,⟨(R u53 Z2819 53),(R Z6277 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4090 u15 15) u79 79) u109 109),Z7586,(R u68 Z372 68)⟩,⟨Z1355,(R (R Z5010 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2243,Z5573,Z2243,Z2243⟩,⟨(R Z2998 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z619,(R (R Z4329 u91 91) u106 106),(R (R Z7807 u64 64) u128 128),Z619⟩,⟨(R u65 Z1692 65),(R Z5225 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u128 128),(R Z5783 u106 106),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z3261 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4589 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z5357,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2701,Z5974,Z2701,Z2701⟩,⟨Z3613,Z7076,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R Z7367 u47 47),(R u68 Z170 68)⟩,⟨(R u86 Z1212 86),(R (R Z4948 u15 15) u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2080,(R Z5494 u91 91),Z2080,Z2080⟩,⟨Z2865,(R Z6334 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4116 u15 15) u79 79),(R (R Z7632 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1433 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2276,Z5675,Z2276,Z2276⟩,⟨(R u121 Z3037 121),(R (R Z6626 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4386,(R (R Z7837 u46 46) u47 47),(R u14 Z669 14)⟩,⟨(R Z1764 u106 106),Z5265,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z5810,Z2576,Z2576⟩,⟨Z3386,(R (R Z6900 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4634 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,Z5389,Z1966,Z1966⟩,⟨(R u53 Z2724 53),Z6077,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,(R Z7128 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7191,(R u65 Z24 65)⟩,⟨(R u86 Z1121 86),Z4692,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2008,Z5414,Z2008,Z2008⟩,⟨(R u117 Z2749 117),(R Z6154 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z3898 u15 15) u79 79),(R (R Z7483 u46 46) u47 47),(R u86 Z270 86)⟩,⟨(R u121 Z1280 121),(R (R Z4970 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5531,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2920 57),Z6418,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4242,(R (R Z7727 u46 46) u47 47),(R Z543 u91 91)⟩,⟨Z1499,(R (R Z5046 u15 15) u79 79),Z1499,Z1499⟩,⟨(R (R Z2400 u78 78) u106 106),Z5736,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3104 u128 128),(R Z6694 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z5299,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,(R Z5834 u109 109),Z2648,Z2648⟩,⟨Z3498,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1151,Z4730,Z1151,Z1151⟩,⟨Z2032,(R (R Z5456 u91 91) u109 109),Z2032,Z2032⟩,⟨(R u117 Z2785 117),(R Z6224 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4068 u15 15) u79 79),Z7544,(R u4 Z341 4)⟩,⟨(R Z1336 u94 94),(R (R Z4998 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,Z5555,Z2224,Z2224⟩,⟨(R u121 Z2940 121),Z6474,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4294,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),Z5206,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5764 u106 106) u109 109),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6768,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z940,(R (R Z4558 u106 106) u109 109),Z940,Z940⟩,⟨(R u68 Z1862 68),(R Z5325 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,Z5864,Z2677,Z2677⟩,⟨Z3570,(R (R Z7052 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3828,(R (R Z7306 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1177,(R (R Z4935 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2065,(R Z5479 u91 91),Z2065,Z2065⟩,⟨(R u117 Z2833 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4100 u15 15) u79 79),(R (R Z7594 u47 47) u94 94),(R u68 Z379 68)⟩,⟨Z1394,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1394,Z1394⟩,⟨Z2254,Z5582,Z2254,Z2254⟩,⟨(R u57 Z3002 57),(R Z6546 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4350 u91 91),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1712,Z5231,Z1712,Z1712⟩,⟨(R Z2505 u128 128),(R Z5788 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3331,(R (R Z6855 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z987 4),Z4600,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R Z5365 u109 109),Z1937,Z1937⟩,⟨Z2706,Z5994,Z2706,Z2706⟩,⟨Z3635,Z7087,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R (R Z7391 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u57 Z2086 57),(R Z5500 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2880 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4120 u15 15) u79 79),(R Z7656 u46 46),Z436⟩,⟨(R Z1444 u91 91),(R (R (R Z5030 u15 15) u79 79) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2289 u106 106),Z5687,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R Z6642 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z758,Z4405,(R (R Z7842 u64 64) u128 128),Z758⟩,⟨Z1787,(R Z5270 u106 106),Z1787,Z1787⟩,⟨Z2598,Z5815,Z2598,Z2598⟩,⟨Z3417,(R (R Z6931 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4647 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1970,(R Z5393 u109 109),Z1970,Z1970⟩,⟨(R u53 Z2729 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,Z7150,(R u1 Z5 1)⟩,⟨(R u117 Z1062 117),Z4674,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z5402,Z1975,Z1975⟩,⟨(R u117 Z2737 117),Z6114,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R (R Z7397 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2123 121),(R Z5505 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z6374,Z2892,Z2892⟩⟩,⟨⟨Z469,Z4206,(R (R (R Z7684 u46 46) u64 64) u128 128),Z469⟩,⟨Z1470,(R (R (R Z5035 u15 15) u79 79) u109 109),Z1470,Z1470⟩,⟨(R Z2294 u106 106),Z5705,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z6658 u46 46),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4418,(R (R Z7848 u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1802,Z5281,Z1802,Z1802⟩,⟨Z2608,(R Z5822 u109 109),Z2608,Z2608⟩,⟨Z3427,(R (R Z6958 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7217 u94 94),(R u65 Z29 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4704,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2014,(R (R Z5423 u91 91) u109 109),Z2014,Z2014⟩,⟨(R u53 Z2754 53),Z6170,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4053 u15 15) u79 79),Z7499,(R Z306 u15 15)⟩,⟨Z1300,(R (R Z4975 u15 15) u79 79),Z1300,Z1300⟩,⟨(R Z2210 u47 47),Z5540,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2928 57),(R Z6434 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4252,(R (R Z7738 u47 47) u94 94),(R u4 Z551 4)⟩,⟨Z1553,(R (R Z5051 u15 15) u79 79),Z1553,Z1553⟩,⟨(R Z2448 u109 109),Z5751,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u86 Z901 86),Z4530,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1834 4),Z5306,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z5846,Z2661,Z2661⟩,⟨Z3538,(R (R Z7021 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R (R Z4923 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2044,(R Z5463 u91 91),Z2044,Z2044⟩,⟨Z2806,Z6234,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7567,(R u4 Z352 4)⟩,⟨Z1343,(R (R Z5003 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2236,(R Z5562 u109 109),Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z6494 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4306,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5214 u91 91) u109 109),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2485,(R Z5773 u106 106),Z2485,Z2485⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6783 u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4572 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),Z5333,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2689,Z5869,Z2689,Z2689⟩,⟨Z3586,(R Z7064 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R (R Z7352 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1182,(R (R Z4941 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2071,(R (R Z5484 u91 91) u109 109),Z2071,Z2071⟩,⟨(R u117 Z2844 117),Z6306,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4107 u15 15) u79 79),Z7610,(R u1 Z402 1)⟩,⟨(R Z1415 u32 32),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,(R Z5653 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3013 57),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4364 u91 91),(R (R Z7827 u46 46) u47 47),(R u14 Z655 14)⟩,⟨Z1736,Z5252,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5794 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,(R (R Z6878 u46 46) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1004 68),Z4612,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,(R Z5380 u106 106),Z1957,Z1957⟩,⟨Z2714,(R Z6018 u47 47),Z2714,Z2714⟩,⟨Z3647,Z7100,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7165,(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),Z4681,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z5407,Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R Z6130 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R (R Z7443 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z5521,Z2140,Z2140⟩,⟨Z2904,(R Z6390 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4214 u106 106),(R (R Z7693 u46 46) u94 94),(R (R Z491 u78 78) u106 106)⟩,⟨Z1485,(R (R Z5039 u15 15) u79 79),Z1485,Z1485⟩,⟨(R Z2320 u46 46),(R Z5710 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3094,(R Z6674 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z817 1),Z4478,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,(R Z5288 u109 109),Z1813,Z1813⟩,⟨Z2613,(R Z5827 u109 109),Z2613,Z2613⟩,⟨Z3456,(R (R Z6970 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R (R Z7237 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1131,Z4714,Z1131,Z1131⟩,⟨Z2024,(R Z5429 u91 91),Z2024,Z2024⟩,⟨(R u53 Z2759 53),Z6186,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z330,(R (R Z4058 u15 15) u79 79),(R (R Z7511 u64 64) u128 128),Z330⟩,⟨(R Z1312 u58 58),(R (R Z4991 u15 15) u79 79),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2216,(R Z5544 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2932 121),(R (R Z6445 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4269,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 Z560 4)⟩,⟨Z1571,(R (R Z5055 u15 15) u79 79),Z1571,Z1571⟩,⟨(R Z2452 u79 79),(R Z5756 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z6734,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z914,Z4546,Z914,Z914⟩,⟨(R u68 Z1848 68),Z5312,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z5855,Z2667,Z2667⟩,⟨Z3546,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R (R Z4928 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2056,(R (R Z5471 u91 91) u106 106),Z2056,Z2056⟩,⟨(R u53 Z2810 53),Z6266,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4087 u15 15) u79 79),(R Z7578 u94 94),(R u68 Z366 68)⟩,⟨Z1349,(R (R Z5007 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2240,Z5568,Z2240,Z2240⟩,⟨(R u121 Z2977 121),(R Z6524 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,(R Z4314 u91 91),(R (R Z7802 u64 64) u128 128),Z599⟩,⟨Z1659,(R Z5220 u91 91),Z1659,Z1659⟩,⟨Z2493,(R Z5779 u106 106),Z2493,Z2493⟩,⟨(R Z3258 u128 128),(R (R Z6817 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4579 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z5338,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2695,Z5962,Z2695,Z2695⟩,⟨Z3594,Z7070,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R (R Z7359 u47 47) u94 94),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),(R (R Z4945 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2077,(R Z5490 u91 91),Z2077,Z2077⟩,⟨(R u117 Z2848 117),Z6322,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4113 u15 15) u79 79),(R (R Z7627 u46 46) u47 47),(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),(R (R Z5023 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,(R Z5667 u106 106),Z2273,Z2273⟩,⟨(R u121 Z3027 121),(R (R Z6598 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4368 u91 91),(R (R Z7832 u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1761,(R Z5260 u109 109),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5804,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1012 68),Z4620,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,Z5385,Z1963,Z1963⟩,⟨Z2718,Z6042,Z2718,Z2718⟩,⟨Z3674,Z7119,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u86 Z1114 86),Z4689,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2003 u47 47),Z5411,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2745 117),Z6146,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z243 14),Z3884,(R (R Z7467 u64 64) u128 128),(R u14 Z243 14)⟩,⟨(R u121 Z1270 121),(R (R Z4967 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5526,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z2909 u128 128),Z6406,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z517,Z4230,(R (R Z7722 u64 64) u128 128),Z517⟩,⟨(R Z1496 u94 94),(R (R Z5043 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5728 u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4498,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z5294,Z1817,Z1817⟩,⟨Z2639,(R Z5831 u109 109),Z2639,Z2639⟩,⟨Z3488,(R (R Z6991 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R (R Z7247 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,Z4722,Z1137,Z1137⟩,⟨Z2028,(R Z5452 u91 91),Z2028,Z2028⟩,⟨(R u117 Z2782 117),Z6210,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7522 u94 94),(R u4 Z335 4)⟩,⟨Z1329,(R (R Z4995 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2221,(R Z5550 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z6462,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4282 u109 109),(R (R Z7760 u47 47) u94 94),(R u4 Z566 4)⟩,⟨Z1594,Z5196,Z1594,Z1594⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5760 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3205 u128 128),(R Z6744 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z932,Z4552,Z932,Z932⟩,⟨(R u68 Z1857 68),(R (R Z5319 u91 91) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,Z5860,Z2671,Z2671⟩,⟨Z3563,Z7038,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,Z7301,(R u4 Z152 4)⟩,⟨Z1172,(R (R Z4932 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2061,(R Z5476 u91 91),Z2061,Z2061⟩,⟨(R u53 Z2820 53),(R Z6278 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4092 u15 15) u79 79) u109 109),(R (R Z7587 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1358,(R (R Z5011 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2245,Z5575,Z2245,Z2245⟩,⟨Z2999,(R (R Z6532 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4330 u91 91) u106 106),Z7810,(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),Z5226,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2502,(R Z5785 u106 106),Z2502,Z2502⟩,⟨Z3263,(R (R Z6844 u46 46) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z982 4),(R Z4590 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1919 u109 109),Z5358,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2703,Z5978,Z2703,Z2703⟩,⟨Z3620,Z7077,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3862,(R (R Z7369 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),(R (R Z4949 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2081,(R Z5495 u91 91),Z2081,Z2081⟩,⟨Z2871,Z6342,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4117 u15 15) u79 79),Z7641,(R u65 Z428 65)⟩,⟨Z1435,(R (R Z5027 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2278,(R Z5681 u109 109),Z2278,Z2278⟩,⟨(R u121 Z3039 121),Z6630,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4387,(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨(R Z2581 u58 58),Z5811,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3388,Z6904,Z3388,Z3388⟩⟩,⟨⟨Z1023,(R Z4635 u109 109),Z1023,Z1023⟩,⟨Z1967,(R Z5390 u109 109),Z1967,Z1967⟩,⟨(R u53 Z2725 53),Z6078,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3682,(R Z7131 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7197,(R u65 Z25 65)⟩,⟨(R (R u86 Z1123 86) u94 94),Z4694,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2009,Z5415,Z2009,Z2009⟩,⟨(R u117 Z2750 117),Z6162,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3906,(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1288,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1288,Z1288⟩,⟨Z2189,(R Z5532 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2921 57),Z6422,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4244,(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u14 Z1506 14),(R (R Z5047 u15 15) u79 79),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2432,Z5737,Z2432,Z2432⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,Z4510,Z859,Z859⟩,⟨(R u4 Z1827 4),Z5300,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R Z5835 u109 109),Z2649,Z2649⟩,⟨Z3500,(R Z7005 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,Z7259,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1155,Z4731,Z1155,Z1155⟩,⟨Z2033,(R Z5457 u91 91),Z2033,Z2033⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6226,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4074 u15 15) u79 79),(R (R Z7560 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1337 u94 94),(R (R Z4999 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2225,Z5556,Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R Z6484 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4298,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),Z5207,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5765 u106 106) u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3209 u94 94),(R Z6769 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z941,(R (R Z4559 u106 106) u109 109),Z941,Z941⟩,⟨(R u68 Z1863 68),(R Z5326 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2680,Z5865,Z2680,Z2680⟩,⟨Z3574,Z7056,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R (R Z7331 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1178,(R (R Z4936 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2066,(R Z5480 u91 91),Z2066,Z2066⟩,⟨(R u117 Z2834 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,(R (R Z4101 u15 15) u79 79),(R (R (R Z7596 u64 64) u94 94) u128 128),Z387⟩,⟨Z1396,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1396,Z1396⟩,⟨Z2256,Z5583,Z2256,Z2256⟩,⟨(R u57 Z3003 57),(R Z6549 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4354 u91 91),(R (R Z7817 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1720,Z5232,Z1720,Z1720⟩,⟨(R Z2506 u128 128),(R Z5790 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3337,Z6861,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z989 4),Z4604,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1945 u46 46),Z5372,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2707,Z6002,Z2707,Z2707⟩,⟨Z3637,(R Z7091 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3868,(R (R Z7392 u46 46) u47 47),(R u1 Z176 1)⟩,⟨(R u86 Z1221 86),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2089 57),(R Z5501 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2881 u64 64),Z6350,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,Z4190,(R (R Z7659 u64 64) u128 128),Z440⟩,⟨Z1447,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1447,Z1447⟩,⟨(R Z2290 u106 106),Z5697,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3073 u58 58) u64 64),Z6646,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z771 14),Z4406,(R (R Z7843 u46 46) u47 47),(R u14 Z771 14)⟩,⟨Z1788,(R Z5273 u106 106),Z1788,Z1788⟩,⟨Z2601,Z5816,Z2601,Z2601⟩,⟨Z3420,Z6934,Z3420,Z3420⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z4652,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1971,(R Z5394 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2731 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3696,(R Z7141 u46 46),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R (R Z7151 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u117 Z1064 117),Z4676,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z5403,Z1976,Z1976⟩,⟨(R u117 Z2738 117),Z6118,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R (R Z7410 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),(R Z5506 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,Z6378,Z2895,Z2895⟩⟩,⟨⟨(R Z487 u78 78),Z4209,(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1471,(R (R Z5036 u15 15) u79 79),Z1471,Z1471⟩,⟨(R (R Z2316 u46 46) u47 47),Z5706,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3086,(R Z6662 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4419,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1803,Z5282,Z1803,Z1803⟩,⟨Z2609,(R Z5823 u109 109),Z2609,Z2609⟩,⟨Z3428,Z6964,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7221,(R u65 Z30 65)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4706,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2018,(R Z5424 u91 91),Z2018,Z2018⟩,⟨(R u53 Z2755 53),Z6174,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z317,(R (R Z4054 u15 15) u79 79),(R (R Z7500 u64 64) u128 128),Z317⟩,⟨Z1302,(R (R Z4976 u15 15) u79 79),Z1302,Z1302⟩,⟨(R Z2212 u47 47),Z5541,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6438 u47 47),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4254 u91 91),(R Z7739 u94 94),(R u4 Z554 4)⟩,⟨Z1564,(R (R Z5052 u15 15) u79 79),Z1564,Z1564⟩,⟨(R (R Z2449 u79 79) u109 109),Z5752,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u86 Z903 86),Z4534,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1836 4),Z5308,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z5849,Z2663,Z2663⟩,⟨Z3539,(R (R Z7026 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3793,(R (R Z7286 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R (R Z4925 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2050,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2050,Z2050⟩,⟨(R u53 Z2807 53),Z6246,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7574 u46 46),(R u4 Z353 4)⟩,⟨Z1344,(R (R (R Z5004 u15 15) u79 79) u109 109),Z1344,Z1344⟩,⟨Z2237,(R Z5563 u109 109),Z2237,Z2237⟩,⟨(R u121 Z2973 121),Z6498,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4309,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5216 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2487,(R Z5775 u106 106),Z2487,Z2487⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6789 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4574 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1885 53),Z5334,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2691,Z5871,Z2691,Z2691⟩,⟨Z3589,(R Z7065 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R Z7353 u94 94),(R u68 Z164 68)⟩,⟨Z1189,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1189,Z1189⟩,⟨Z2072,(R (R Z5485 u91 91) u109 109),Z2072,Z2072⟩,⟨(R u117 Z2845 117),(R Z6310 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4108 u15 15) u79 79),(R (R Z7617 u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R Z1417 u32 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2266,(R Z5663 u106 106),Z2266,Z2266⟩,⟨(R u57 Z3014 57),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4365 u91 91),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u14 Z657 14)⟩,⟨Z1744,Z5255,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5795 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1006 68),Z4616,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,(R Z5381 u106 106),Z1959,Z1959⟩,⟨Z2715,Z6022,Z2715,Z2715⟩,⟨Z3649,(R Z7103 u46 46),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R (R Z7166 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u86 Z1103 86),Z4682,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1998 u47 47),Z5408,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2742 117),Z6138,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3881,(R Z7447 u94 94),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5523,Z2145,Z2145⟩,⟨(R Z2906 u128 128),Z6394,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4216 u106 106),(R (R (R Z7696 u64 64) u94 94) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1487,(R (R Z5040 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2388,(R Z5716 u106 106),Z2388,Z2388⟩,⟨Z3098,(R Z6678 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z819 1),(R Z4482 u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,(R Z5289 u109 109),Z1814,Z1814⟩,⟨Z2623,(R Z5828 u109 109),Z2623,Z2623⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R Z7238 u94 94),(R u65 Z34 65)⟩,⟨Z1132,Z4717,Z1132,Z1132⟩,⟨Z2025,(R Z5430 u91 91),Z2025,Z2025⟩,⟨(R u53 Z2761 53),Z6190,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4060 u15 15) u79 79),Z7513,(R Z332 u79 79)⟩,⟨(R Z1313 u58 58),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2217,(R Z5547 u106 106),Z2217,Z2217⟩,⟨(R u121 Z2933 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4274 u106 106),(R (R Z7751 u47 47) u94 94),(R u4 Z561 4)⟩,⟨(R u96 Z1581 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5757 u106 106),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R (R Z3180 u58 58) u64 64),Z6737,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z917,Z4548,Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z5313 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z5856,Z2668,Z2668⟩,⟨Z3547,(R Z7034 u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1166,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1166,Z1166⟩,⟨Z2057,(R (R Z5472 u91 91) u106 106),Z2057,Z2057⟩,⟨(R u53 Z2817 53),Z6270,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4088 u15 15) u79 79),Z7582,(R u68 Z367 68)⟩,⟨Z1352,(R (R Z5008 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2241,Z5570,Z2241,Z2241⟩,⟨(R u121 Z2979 121),Z6526,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4322 u91 91),Z7803,(R u14 Z607 14)⟩,⟨(R u1 Z1663 1),(R Z5221 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,(R Z5780 u106 106),Z2495,Z2495⟩,⟨(R Z3259 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4585 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5339,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2697,Z5966,Z2697,Z2697⟩,⟨Z3595,Z7071,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R Z7360 u94 94),(R u68 Z168 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4946 u15 15) u79 79),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2078,(R Z5492 u91 91),Z2078,Z2078⟩,⟨Z2857,Z6326,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4114 u15 15) u79 79),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u96 Z1431 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2274,(R Z5668 u106 106),Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z6602,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4374,Z7835,(R u14 Z664 14)⟩,⟨(R Z1762 u106 106),Z5263,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5806,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z6897 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4625 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1964,Z5386,Z1964,Z1964⟩,⟨(R u53 Z2721 53),Z6054,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R Z7124 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u86 Z1115 86),Z4690,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2004,Z5412,Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z6150,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3885,(R (R Z7478 u64 64) u128 128),(R Z251 u22 22)⟩,⟨(R u121 Z1271 121),(R (R Z4968 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2160 u58 58),Z5528,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z2910 u128 128),(R Z6410 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z523,Z4234,(R Z7724 u47 47),Z523⟩,⟨(R Z1497 u94 94),(R (R Z5044 u15 15) u79 79),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5729 u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3102,(R (R Z6688 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z845 65),Z4501,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5297,Z1818,Z1818⟩,⟨Z2645,(R Z5832 u109 109),Z2645,Z2645⟩,⟨Z3489,(R (R Z6997 u46 46) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R Z7248 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1141,Z4726,Z1141,Z1141⟩,⟨Z2029,(R Z5453 u91 91),Z2029,Z2029⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6218 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4064 u15 15) u79 79) u91 91),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z339 4)⟩,⟨Z1334,(R (R Z4996 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2222,(R Z5551 u109 109),Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6466,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4290,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z574 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5198 u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5761 u106 106) u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6746,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z935,(R Z4553 u106 106),Z935,Z935⟩,⟨(R u68 Z1859 68),(R Z5320 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,Z5861,Z2673,Z2673⟩,⟨Z3564,Z7042,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,Z7302,(R u4 Z153 4)⟩,⟨Z1174,(R (R Z4933 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2062,(R Z5477 u91 91),Z2062,Z2062⟩,⟨(R u53 Z2821 53),Z6286,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4096 u15 15) u79 79),(R Z7588 u94 94),(R u68 Z377 68)⟩,⟨Z1363,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1363,Z1363⟩,⟨Z2247,Z5576,Z2247,Z2247⟩,⟨(R u57 Z3000 57),(R Z6534 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4338 u91 91) u109 109),(R (R Z7811 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1698 65),(R Z5227 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),(R Z5786 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3317,(R (R (R Z6847 u64 64) u94 94) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z984 4),Z4596,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z5359,Z1924,Z1924⟩,⟨Z2704,Z5986,Z2704,Z2704⟩,⟨Z3632,(R (R Z7081 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3863,(R (R Z7382 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),(R (R Z4950 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2082,(R Z5496 u91 91),Z2082,Z2082⟩,⟨Z2875,(R (R Z6345 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4118 u15 15) u79 79),(R (R Z7642 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u96 Z1438 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2285,(R Z5682 u109 109),Z2285,Z2285⟩,⟨Z3052,Z6634,Z3052,Z3052⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4390 u109 109),(R Z7840 u47 47),(R (R u14 Z677 14) u46 46)⟩,⟨Z1771,(R Z5268 u106 106),Z1771,Z1771⟩,⟨(R Z2582 u58 58),Z5813,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3412,Z6910,Z3412,Z3412⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4637 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,(R Z5391 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2726 53),(R Z6086 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3683,(R (R Z7133 u46 46) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7201 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R u86 Z1124 86) u94 94),Z4696,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2010,Z5417,Z2010,Z2010⟩,⟨(R u117 Z2751 117),(R (R Z6165 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z291,Z3930,(R (R (R Z7487 u47 47) u64 64) u128 128),Z291⟩,⟨Z1290,(R (R Z4972 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2191,(R Z5534 u109 109),Z2191,Z2191⟩,⟨(R u57 Z2922 57),Z6425,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4246,(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1507,(R (R Z5048 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2433,Z5742,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,(R Z4513 u106 106),Z864,Z864⟩,⟨(R u4 Z1828 4),Z5302,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,(R Z5836 u109 109),Z2658,Z2658⟩,⟨Z3501,(R (R Z7008 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R (R Z7264 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1156,Z4732,Z1156,Z1156⟩,⟨Z2036,(R Z5459 u91 91),Z2036,Z2036⟩,⟨(R u117 Z2787 117),(R (R Z6229 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4076 u15 15) u79 79),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1338,(R (R Z5000 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2226,Z5557,Z2226,Z2226⟩,⟨(R u121 Z2942 121),Z6486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4299,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),(R Z5211 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2481,(R (R Z5766 u106 106) u109 109),Z2481,Z2481⟩,⟨Z3211,(R Z6775 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z956,(R Z4565 u106 106),Z956,Z956⟩,⟨(R u68 Z1864 68),Z5329,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2681,Z5866,Z2681,Z2681⟩,⟨Z3575,Z7057,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R (R Z7342 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1179,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1179,Z1179⟩,⟨Z2067,(R (R Z5481 u91 91) u109 109),Z2067,Z2067⟩,⟨(R u117 Z2835 117),Z6294,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4104 u15 15) u79 79),Z7599,(R u1 Z389 1)⟩,⟨Z1398,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1398,Z1398⟩,⟨Z2258,Z5584,Z2258,Z2258⟩,⟨(R u57 Z3010 57),(R Z6550 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4358 u91 91),(R (R Z7822 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨Z1726,Z5233,Z1726,Z1726⟩,⟨Z2507,(R Z5791 u109 109),Z2507,Z2507⟩,⟨Z3341,(R (R Z6868 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z990 4),Z4606,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),(R Z5373 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2709,Z6006,Z2709,Z2709⟩,⟨Z3641,Z7093,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3873,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u57 Z2095 57),(R Z5502 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2882,Z6358,Z2882,Z2882⟩⟩,⟨⟨(R u14 Z447 14),(R Z4194 u91 91),(R (R Z7672 u64 64) u128 128),(R u14 Z447 14)⟩,⟨Z1450,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1450,Z1450⟩,⟨(R Z2291 u106 106),Z5700,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z6650 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z773 14),Z4410,(R Z7844 u46 46),(R u14 Z773 14)⟩,⟨Z1789,(R Z5274 u106 106),Z1789,Z1789⟩,⟨Z2602,(R Z5817 u109 109),Z2602,Z2602⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z4656,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1972,(R Z5395 u109 109),Z1972,Z1972⟩,⟨(R u53 Z2732 53),Z6102,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3707,(R Z7142 u47 47),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R (R Z7157 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u117 Z1065 117),Z4678,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z5404,Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z6122,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,Z7428,(R u65 Z212 65)⟩,⟨Z1235,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1235,Z1235⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5507 u91 91),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z2897,Z6382,Z2897,Z2897⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4210,(R (R Z7687 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1472,(R (R Z5037 u15 15) u79 79),Z1472,Z1472⟩,⟨(R (R Z2318 u46 46) u47 47),Z5707,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3088,Z6666,Z3088,Z3088⟩⟩,⟨⟨Z811,(R Z4473 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),Z811⟩,⟨Z1805,Z5284,Z1805,Z1805⟩,⟨Z2610,(R Z5824 u109 109),Z2610,Z2610⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7223 u46 46),(R u65 Z31 65)⟩,⟨Z1129,Z4707,Z1129,Z1129⟩,⟨Z2020,(R Z5427 u91 91),Z2020,Z2020⟩,⟨(R u53 Z2756 53),Z6178,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4056 u15 15) u79 79),Z7501,(R Z328 u79 79)⟩,⟨Z1305,(R (R Z4977 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2213,(R Z5542 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2930 121),(R Z6440 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4258,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 Z555 4)⟩,⟨Z1566,(R (R Z5053 u15 15) u79 79),Z1566,Z1566⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z5753 u106 106) u109 109),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z905,Z4537,Z905,Z905⟩,⟨(R u4 Z1837 4),Z5309,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z5851,Z2665,Z2665⟩,⟨Z3540,(R (R Z7030 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R (R Z7287 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,(R (R Z4926 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2052,(R (R Z5467 u91 91) u106 106),Z2052,Z2052⟩,⟨(R u53 Z2808 53),Z6250,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4085 u15 15) u79 79),Z7576,(R u68 Z361 68)⟩,⟨Z1346,(R (R Z5005 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2238,(R Z5564 u109 109),Z2238,Z2238⟩,⟨(R u121 Z2974 121),Z6510,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4310,(R (R Z7796 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5218 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2489,(R Z5776 u106 106),Z2489,Z2489⟩,⟨Z3256,(R (R Z6792 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R Z969 u91 91),(R Z4577 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1888 53),Z5336,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2693,Z5954,Z2693,Z2693⟩,⟨Z3591,Z7066,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R Z7356 u94 94),(R u68 Z165 68)⟩,⟨Z1192,(R (R Z4943 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2073,(R (R Z5487 u91 91) u109 109),Z2073,Z2073⟩,⟨(R u117 Z2846 117),Z6314,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4109 u15 15) u79 79),(R (R Z7622 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1418,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1418,Z1418⟩,⟨Z2267,(R (R Z5664 u106 106) u109 109),Z2267,Z2267⟩,⟨(R u57 Z3015 57),Z6578,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4366 u91 91),(R Z7830 u47 47),(R u14 Z658 14)⟩,⟨Z1750,(R Z5258 u106 106),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5800,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1008 68),Z4617,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,(R Z5382 u109 109),Z1961,Z1961⟩,⟨Z2716,(R (R Z6026 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3651,(R (R Z7117 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R Z7167 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R u86 Z1105 86),Z4683,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2000,Z5409,Z2000,Z2000⟩,⟨(R u117 Z2743 117),Z6140,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3882,(R (R Z7449 u46 46) u94 94),(R u65 Z219 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,(R Z5524 u109 109),Z2151,Z2151⟩,⟨(R Z2907 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z4220,Z7699,(R Z514 u15 15)⟩,⟨Z1490,(R (R Z5041 u15 15) u79 79),Z1490,Z1490⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5726 u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3099 u128 128),Z6682,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4490,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,(R Z5290 u109 109),Z1815,Z1815⟩,⟨Z2634,(R Z5829 u109 109),Z2634,Z2634⟩,⟨Z3471,(R Z6978 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,Z7242,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,Z4718,Z1134,Z1134⟩,⟨Z2026,(R (R Z5446 u91 91) u109 109),Z2026,Z2026⟩,⟨(R u117 Z2780 117),(R Z6194 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4061 u15 15) u79 79) u91 91),Z7520,(R Z333 u79 79)⟩,⟨Z1316,(R (R Z4993 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2219,(R Z5548 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2934 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4278,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 Z563 4)⟩,⟨(R u96 Z1583 96),(R Z5193 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,(R Z5758 u106 106),Z2454,Z2454⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z6738 u94 94),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z924,Z4550,Z924,Z924⟩,⟨(R u68 Z1853 68),(R (R Z5317 u91 91) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z5858,Z2669,Z2669⟩,⟨Z3548,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3808,Z7295,(R u4 Z144 4)⟩,⟨Z1167,(R (R Z4930 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2058,(R (R Z5473 u91 91) u109 109),Z2058,Z2058⟩,⟨(R u53 Z2818 53),Z6274,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4089 u15 15) u79 79) u109 109),(R Z7584 u46 46),(R u68 Z371 68)⟩,⟨Z1353,(R (R Z5009 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2242,Z5571,Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R (R Z6529 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4325 u91 91),Z7806,(R u14 Z609 14)⟩,⟨(R u65 Z1689 65),Z5224,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z5782 u106 106),Z2498,Z2498⟩,⟨(R Z3260 u128 128),(R Z6829 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4586 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R Z5355 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2700,Z5970,Z2700,Z2700⟩,⟨Z3596,(R Z7072 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u68 Z169 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4947 u15 15) u79 79),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2079,(R Z5493 u91 91),Z2079,Z2079⟩,⟨Z2859,Z6330,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4115 u15 15) u79 79),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u96 Z1432 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2275,(R Z5671 u106 106),Z2275,Z2275⟩,⟨(R u121 Z3036 121),Z6623,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4382 u106 106),(R (R Z7836 u64 64) u128 128),(R u14 Z666 14)⟩,⟨(R Z1763 u106 106),Z5264,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,Z5809,Z2560,Z2560⟩,⟨Z3385,Z6899,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4633 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1965,Z5388,Z1965,Z1965⟩,⟨(R u53 Z2722 53),(R Z6062 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3677,(R (R Z7127 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R (R Z7172 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u86 Z1118 86),Z4691,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2007,Z5413,Z2007,Z2007⟩,⟨(R u117 Z2748 117),(R Z6153 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3886,(R (R Z7482 u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R u121 Z1279 121),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5530,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2911 u128 128),Z6414,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4238,(R (R Z7726 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),(R (R Z5045 u15 15) u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5730 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z6690 u46 46) u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4502,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z5298,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,(R Z5833 u109 109),Z2646,Z2646⟩,⟨Z3495,(R Z6999 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R (R Z7254 u47 47) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,Z4729,Z1146,Z1146⟩,⟨Z2030,(R Z5455 u91 91),Z2030,Z2030⟩,⟨(R u117 Z2784 117),(R Z6222 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4066 u15 15) u79 79),(R (R Z7538 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R Z1335 u94 94),(R (R Z4997 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2223,Z5553,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6470,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4291,(R (R (R Z7763 u46 46) u47 47) u94 94),(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),Z5201,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5762 u106 106) u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z938,(R (R Z4557 u106 106) u109 109),Z938,Z938⟩,⟨(R u68 Z1860 68),(R Z5322 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,Z5862,Z2675,Z2675⟩,⟨Z3566,Z7048,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R Z7303 u46 46),(R u4 Z154 4)⟩,⟨Z1176,(R (R Z4934 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2064,(R Z5478 u91 91),Z2064,Z2064⟩,⟨(R u53 Z2822 53),(R (R Z6289 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4097 u15 15) u79 79),(R (R Z7593 u46 46) u94 94),(R u68 Z378 68)⟩,⟨Z1367,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),Z1367,Z1367⟩,⟨Z2248,Z5579,Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R Z6542 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4346 u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1706,Z5229,Z1706,Z1706⟩,⟨(R Z2504 u128 128),(R Z5787 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3319,(R Z6853 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z986 4),Z4599,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,Z5362,Z1928,Z1928⟩,⟨Z2705,(R Z5990 u94 94),Z2705,Z2705⟩,⟨Z3633,Z7086,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3864,(R (R Z7387 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,(R Z5498 u91 91),Z2083,Z2083⟩,⟨Z2878,(R (R Z6346 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4119 u15 15) u79 79),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1439 96),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2287,(R Z5686 u109 109),Z2287,Z2287⟩,⟨Z3062,(R Z6638 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4398,(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R u14 Z678 14) u46 46)⟩,⟨Z1782,(R (R Z5269 u106 106) u109 109),Z1782,Z1782⟩,⟨(R Z2585 u58 58),Z5814,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3413,(R (R Z6916 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4646 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1969,(R Z5392 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2728 53),(R Z6092 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3684,(R Z7135 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z7207,(R u65 Z27 65)⟩,⟨(R u86 Z1125 86),Z4698,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2011,(R (R Z5421 u91 91) u106 106),Z2011,Z2011⟩,⟨(R u117 Z2752 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3934 u106 106),(R (R Z7488 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1291,(R (R Z4973 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2198,Z5535,Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z6426,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,Z4248,(R Z7736 u94 94),Z546⟩,⟨(R u14 Z1510 14),(R (R Z5049 u15 15) u79 79),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2435,Z5746,Z2435,Z2435⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4521 u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1831 4),Z5303,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,(R Z5837 u109 109),Z2659,Z2659⟩,⟨Z3503,Z7014,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,(R (R Z7271 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,(R (R Z4921 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2038,(R Z5461 u91 91),Z2038,Z2038⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6230 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4077 u15 15) u79 79),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1339 u94 94),(R (R Z5001 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2232,Z5558,Z2232,Z2232⟩,⟨(R u121 Z2943 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4302,(R (R Z7786 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5212 u91 91) u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2482,(R (R Z5767 u106 106) u109 109),Z2482,Z2482⟩,⟨(R (R Z3232 u47 47) u64 64),Z6777,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4566 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R Z5330 u106 106),Z1871,Z1871⟩,⟨Z2683,Z5867,Z2683,Z2683⟩,⟨Z3577,(R Z7058 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R Z7343 u94 94),(R u68 Z161 68)⟩,⟨Z1180,(R (R Z4938 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2068,(R (R Z5482 u91 91) u109 109),Z2068,Z2068⟩,⟨(R u117 Z2836 117),Z6298,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4105 u15 15) u79 79),(R Z7601 u46 46),(R u1 Z395 1)⟩,⟨Z1403,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1403,Z1403⟩,⟨Z2259,Z5585,Z2259,Z2259⟩,⟨(R u57 Z3011 57),(R (R Z6554 u46 46) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4359 u91 91),(R Z7824 u47 47),(R u14 Z653 14)⟩,⟨Z1729,Z5234,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5792 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R (R Z6873 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,(R (R Z5374 u106 106) u109 109),Z1952,Z1952⟩,⟨Z2710,Z6010,Z2710,Z2710⟩,⟨Z3642,(R (R Z7094 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3874,(R Z7395 u47 47),(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u57 Z2100 57),(R Z5503 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2883 u64 64),(R Z6362 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4196 u91 91),(R (R Z7677 u64 64) u128 128),(R u14 Z459 14)⟩,⟨Z1459,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1459,Z1459⟩,⟨(R Z2292 u106 106),Z5701,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z6652 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4414,(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨Z1790,(R Z5276 u106 106),Z1790,Z1790⟩,⟨Z2606,(R Z5819 u109 109),Z2606,Z2606⟩,⟨Z3424,(R (R Z6945 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z4670,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1973,(R Z5396 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2735 53),Z6106,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3708,(R (R Z7144 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34252 ok34252)
