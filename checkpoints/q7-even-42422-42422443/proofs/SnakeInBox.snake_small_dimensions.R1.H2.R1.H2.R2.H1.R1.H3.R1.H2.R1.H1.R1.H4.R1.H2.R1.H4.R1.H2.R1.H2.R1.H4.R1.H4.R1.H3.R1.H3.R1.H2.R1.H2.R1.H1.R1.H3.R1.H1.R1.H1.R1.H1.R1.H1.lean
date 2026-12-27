import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35806 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7231916387398939181068) (lf 90117)) (node (lf 15637815465) (lf 125353251864660) (lf 1153040264614051902) (lf 15637815465)) (node (lf 14698504331) (lf 8265123224305089069100) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 1135020364117442638) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885787659) (lf 3342697) (lf 972878684514615316) (lf 2885787659)) (node (lf 1450033) (lf 139646903238768) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 8265105214304626065460) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 1035947768579670106) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 14630838362) (lf 846777895753318432) (lf 12013723795)) (node (lf 32439015923739) (lf 113263388508236) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 1135030259721961526) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 1022407285298987028) (lf 2056411) (lf 2056411))) (node (node (lf 87971266199692) (lf 1144013270325116980) (lf 104465416306736) (lf 87971266199692)) (node (lf 55531042086981) (lf 139654889193596) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1144016568390123578) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 1507451) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3359055) (lf 122055186694156) (lf 1597579)) (node (lf 12550758539) (lf 1008923973335646294) (lf 17181491270) (lf 12550758539)) (node (lf 130305886822541) (lf 1144008871808794668) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 1135030259721961556) (lf 893003) (lf 893003))) (node (node (lf 9887797105876965343236) (lf 3473779) (lf 828750302432985110) (lf 9887797105876965343236)) (node (lf 3691405347) (lf 117659287601196) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 1035926877858742324) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1135030259722092640) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 16912449543) (lf 8560181050895361425440) (lf 10256777027746147745798)) (node (lf 4094124077) (lf 126457662455886) (lf 4094124077) (lf 4094124077)) (node (lf 123159866572952) (lf 8043699252721969889338) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089087) (lf 1022408385615937568) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 8926396470) (lf 12617973820) (lf 11476967587)) (node (lf 118211393167559) (lf 963864884029079596) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564909264) (lf 8486466156383682871372) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195163) (lf 1022435875420307518) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3424599) (lf 7305658328797149446158) (lf 188423)) (node (lf 103915728511141) (lf 1026943867054456837) (lf 127558247841886) (lf 103915728511141)) (node (lf 114912858300615) (lf 837768492375031860) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958091) (lf 8412697199984778100822) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3441021) (lf 8560181045397803286550) (lf 1140973581)) (node (lf 1387137825643986964) (lf 123157382692916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 112155823800374) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 139646433427568) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 963864887317676076) (lf 882806693040783396) (lf 12416393367)) (node (lf 139100905971885) (lf 125358687682646) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034775) (lf 9298086856935755857978) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099734106334) (lf 1022420480512458788) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436579) (lf 1008908580038639674) (lf 972891881070067792) (lf 125906229436579)) (node (lf 5973286981) (lf 918828887621337132) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 9371972922318135263308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 15235416144) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3342687) (lf 122055320911886) (lf 1384583)) (node (lf 12819243175) (lf 125353251962980) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297806) (lf 927840484922605620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389500973) (lf 9298194958719975735382) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 12080021511) (lf 972878684917268506) (lf 14026940557)) (node (lf 65425170161703) (lf 917558) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 981902372551442486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 15234859020) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 98965106638900) (lf 17181229094) (lf 12550627475)) (node (lf 175926021685280) (lf 138553498501216) (lf 175926021685280) (lf 175926021685280)) (node (lf 123710025162959) (lf 8412697184591615311930) (lf 123710025162959) (lf 123710025162959)) (node (lf 3416479) (lf 1044959919260631078) (lf 3416479) (lf 3416479))) (node (node (lf 1035920284480454790) (lf 112159246647372) (lf 7674728343549600366652) (lf 1035920284480454790)) (node (lf 1663051) (lf 9371873825534146887724) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 9371909873022863589454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 5903597691702104670220) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 846777894411141132) (lf 286739)) (node (lf 3959791659) (lf 126452897726548) (lf 8560181070686570725444) (lf 3959791659)) (node (lf 59928820162629) (lf 981879284820557868) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 1008923970718318676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3506539) (lf 103364025614356) (lf 9597722763)) (node (lf 7583703081) (lf 139646903238776) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 8412697181293080428596) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089199) (lf 1135026961187209306) (lf 2089199) (lf 2089199))) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 972878685319921696) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 123158993305676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865737) (lf 125352379449398) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065690684) (lf 15234924564) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 103364831641740) (lf 102263641554998) (lf 8560226095687728234544) (lf 103364831641740)) (node (lf 125907840344261) (lf 810742496564248620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457250336) (lf 8043708269816829296716) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178773) (lf 17181376635) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 828743704826249230) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1035945571099918422) (lf 1153040265822011472) (lf 33538393350181)) (node (lf 1062963875027697804) (lf 98961684086836) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909387) (lf 125352379449428) (lf 909387) (lf 909387))) (node (node (lf 11611021453) (lf 3375481) (lf 828759098526138390) (lf 11611021453)) (node (lf 12550840499) (lf 126455380754476) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 1144013269855305780) (lf 5839151123) (lf 5839151123)) (node (lf 13651140118577370775602) (lf 1035953266137808996) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 963853893275631750) (lf 17046757502) (lf 1153035864554209312) (lf 963853893275631750)) (node (lf 68723570860077) (lf 139651802185806) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696389844703002698) (lf 918836586081779770) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529086) (lf 1022421579755667488) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 138547391594550) (lf 936853188446388286) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 94566053494828) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214162190496) (lf 8412697194487219961932) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178785) (lf 140754334236734) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3293529) (lf 846777894545358862) (lf 1237127)) (node (lf 130304007577741) (lf 123154228707424) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 8486340042399976734772) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056395) (lf 9298140915524447191126) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 3359103) (lf 1153040261929697302) (lf 2214731789)) (node (lf 103916265447589) (lf 12080578612) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531272257522401300) (lf 1026932871938015286) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16980549813) (lf 1022395190134030348) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 1026915281966759980) (lf 103365099356196) (lf 14563877013)) (node (lf 1564735) (lf 138552827412566) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 102262098264122) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 15235055652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412490009117514285188) (lf 102263641997370) (lf 140751448506448) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 8412634126500250615852) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644037) (lf 112158240014412) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162411) (lf 14496325720) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384581) (lf 3473761) (lf 828744804740546580) (lf 1384581)) (node (lf 16040583345) (lf 125353386246244) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412365) (lf 8412643138097551884340) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 1144031961552978006) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 442375) (lf 17181130778) (lf 1204243)) (node (lf 11437512784544503578646) (lf 112162668904506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653084887) (lf 117655261069366) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 1022398488803180558) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 927840488345157684) (lf 936849889374634032) (lf 14698373275)) (node (lf 4765294659) (lf 15301804132) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 9298140900131284402234) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 15235153968) (lf 3178761) (lf 3178761))) (node (node (lf 7046766631) (lf 1144026463994478597) (lf 7969930291925018607676) (lf 7046766631)) (node (lf 6107553867) (lf 1035922479140995116) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394278) (lf 9298140911126400680014) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 6051198665889813790732) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 140749837533196) (lf 1204357)) (node (lf 1417387) (lf 8926462036) (lf 1153035866970128452) (lf 1417387)) (node (lf 12249124497688531386380) (lf 1008900882047959084) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 128108608659625) (lf 117655797940308) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403045515) (lf 3441009) (lf 8191291198819703324692) (lf 10403045515)) (node (lf 11879686289) (lf 1144052852273938439) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 9298140896832749518900) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129454063665) (lf 8486529217773582450784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836929063844724740) (lf 917511) (lf 140749837697056) (lf 10182836929063844724740)) (node (lf 105015911211163) (lf 13691191372) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584074776) (lf 8053981238) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 208915598770236) (lf 1022435872735952918) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1297089471455625232) (lf 8926167094) (lf 122057602613296) (lf 1297089471455625232)) (node (lf 1026932878448541828) (lf 8412526040109193527340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179297) (lf 9298086866831360507980) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 972880880249536572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3342673) (lf 6124994650483552600078) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1144031962157006934) (lf 8560289163674697580624) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 1026919677798301748) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007659) (lf 126451891093588) (lf 1007659) (lf 1007659))) (node (node (lf 1171471) (lf 3473785) (lf 12349259798) (lf 1171471)) (node (lf 12550824083) (lf 139649520484396) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 102260219002934) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 1144039658134306916) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 94567060127788) (lf 127554087092256) (lf 1677910037)) (node (lf 68723570810925) (lf 15301640276) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 927843783457488954) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953199) (lf 1022435873407041568) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 55528357437477) (lf 139647037456438) (lf 140750240546878) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 7896044227642150830124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811075) (lf 8412724216084984234060) (lf 811075) (lf 811075)) (node (lf 3326241) (lf 1044959921273897028) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335879) (lf 3440987) (lf 140749837549582) (lf 335879)) (node (lf 6936768500368374268044) (lf 1135030259721961479) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 7600977391653600460852) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194661) (lf 9371954913417183887446) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3473791) (lf 6493974574551758274586) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 13690830902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 963883575726948406) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 1022407284762116108) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576596) (lf 94566926450732) (lf 828759099599880230) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 126458467762266) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 8043744288718243676218) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304291885280) (lf 124806919143462) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1368103) (lf 1144016568389681157) (lf 14899675230) (lf 1368103)) (node (lf 15638012103) (lf 9298077842039919706156) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229092) (lf 1026933971449708622) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 14898978910) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646737) (lf 3391845) (lf 87970862596116) (lf 1646737)) (node (lf 12819193999) (lf 1144039658738401380) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192783) (lf 981883680853753908) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135037413527748780) (lf 1008926171352268890) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3422740499) (lf 13691314252) (lf 828753601639006240) (lf 3422740499)) (node (lf 12416614568) (lf 119859250413626) (lf 12416614568) (lf 12416614568)) (node (lf 8191327264458147414166) (lf 1026940568519524406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307161176) (lf 1022425976594284558) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12684894363) (lf 1008905281637974068) (lf 140749837828144) (lf 12684894363)) (node (lf 14161584323) (lf 15436021862) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 1008908578629353530) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293449) (lf 124807321944126) (lf 3293449) (lf 3293449))) (node (node (lf 11342766245) (lf 1035941173053407310) (lf 122058407919676) (lf 11342766245)) (node (lf 13893214411) (lf 1144008871808499756) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 8486529207877977800782) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 8191020978444014092300) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 8191291194421656813580) (lf 1335431)) (node (lf 1400995) (lf 139646903238740) (lf 1153035867104346182) (lf 1400995)) (node (lf 114912724082829) (lf 1035922479812231212) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541313192) (lf 1135026961187029076) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 17181081620) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 102266124582956) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322158224) (lf 9298167918430513791028) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488242360368) (lf 1035951067114553440) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147957909) (lf 983047) (lf 7305793446681575456800) (lf 12147957909)) (node (lf 9224218816401005428890) (lf 117661569302606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008925627905540248) (lf 139646433427510) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513900345131196) (lf 1022425977399590938) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2617548835) (lf 123154362794038) (lf 855787295641944124) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 837764092583657516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345441489) (lf 1035940071327039564) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277079) (lf 140750105632828) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3473749) (lf 828750301896114190) (lf 1351813)) (node (lf 97318390292621) (lf 119855693889626) (lf 127557845188696) (lf 97318390292621)) (node (lf 52232104501263) (lf 1135006070465806388) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941731) (lf 138546787516500) (lf 1941731) (lf 1941731))) (node (node (lf 13892722831) (lf 3219847) (lf 1153024868766679062) (lf 13892722831)) (node (lf 29140480991253) (lf 113261777895476) (lf 29140480991253) (lf 29140480991253)) (node (lf 981902380672499858) (lf 1026922976333217846) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 1135033558256975974) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 837764097751072812) (lf 828759099465662500) (lf 5972893717)) (node (lf 12685107373) (lf 16912449620) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331803290) (lf 8412643141396086767674) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358887615) (lf 140752723378208) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274378863047984037892) (lf 102263641767994) (lf 140750643200068) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 837764096744439852) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 9371954907919625748556) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 15235334214) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3162463) (lf 1153030365788028942) (lf 598033)) (node (lf 8707709974640019669132) (lf 1144037459110920199) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491791) (lf 918833287546896436) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501029) (lf 9298185951520720978006) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 11543085061) (lf 7674638252865355120666) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 14630469686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470535) (lf 125351037141046) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 1022421578413490188) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270046982567772170) (lf 1135001673158066220) (lf 107763280150566) (lf 1270046982567772170)) (node (lf 4228358177) (lf 139652607492186) (lf 4228358177) (lf 4228358177)) (node (lf 12913288357932668993614) (lf 963872582355566650) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3187075) (lf 1022425978204897318) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192706764806) (lf 927853682484691020) (lf 140752388030558) (lf 10847144912192706764806)) (node (lf 14564335817) (lf 8265069181109560524844) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 8412679181188222074958) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 2097379) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7379454317793767374980) (lf 3539301) (lf 1153018271562596372) (lf 7379454317793767374980)) (node (lf 1071953479747289230) (lf 1144040758250029158) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192781) (lf 98963563380788) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 1026940569324912730) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1106004) (lf 7674638256163890004000) (lf 10403094675)) (node (lf 1531963) (lf 12483166266) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 1135026961187029046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 1044959917650018318) (lf 1007707) (lf 1007707))) (node (node (lf 10805747853) (lf 98965107114036) (lf 103365904662576) (lf 10805747853)) (node (lf 1613893) (lf 16912449648) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088654) (lf 1026922977138868282) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3244301) (lf 124809066774616) (lf 3244301) (lf 3244301))) (node (node (lf 11879653541) (lf 1135020364855738446) (lf 1153049060572987452) (lf 11879653541)) (node (lf 13893198019) (lf 963864885774172204) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243913) (lf 1035941171509903438) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408193) (lf 6493974566855176880140) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3359043) (lf 7674638245168773726220) (lf 155659)) (node (lf 15637881001) (lf 125351037140999) (lf 122058542137406) (lf 15637881001)) (node (lf 8043708269824413548682) (lf 8412697176895033917484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227497) (lf 1144027563506401358) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812062219) (lf 3359083) (lf 12349243412) (lf 1812062219)) (node (lf 3288703017) (lf 139646433361927) (lf 3288703017) (lf 3288703017)) (node (lf 101553901350691461298454544) (lf 963869283820683316) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 1035947769116541018) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 15033491552) (lf 855785095008075808) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 13690896460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 1144037459110920246) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 1022425976996937748) (lf 2056379) (lf 2056379))) (node (node (lf 103364831690900) (lf 1144013270459334708) (lf 107763951239216) (lf 103364831690900)) (node (lf 97926090784102505085681668) (lf 6862999537914772619308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 1135009369001230394) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 127558584041576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3408207) (lf 127552744914956) (lf 1335443)) (node (lf 1417261) (lf 1026938371710943318) (lf 1153043563685855302) (lf 1417261)) (node (lf 1062963875027697860) (lf 9372080991117006307372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 892971) (lf 1144037459110920276) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 1153009475603660822) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 119858310889516) (lf 3691405331) (lf 3691405331)) (node (lf 5704933443) (lf 1035926878395613236) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 1144037459111051360) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 16912539772) (lf 1153030366995988512) (lf 84023517546404981246148614)) (node (lf 8389107771) (lf 13825343566) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 8265060181606887161914) (lf 1794139) (lf 1794139)) (node (lf 69826975096895) (lf 1022413883174158368) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013838499) (lf 9060614198) (lf 999902483718062140) (lf 12013838499)) (node (lf 118211393151171) (lf 981879282806997036) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976446263456) (lf 963882477960216652) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244315) (lf 12751495230) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3178841) (lf 6936768483318561112078) (lf 319495)) (node (lf 97318390243469) (lf 1026943867054456839) (lf 17181687902) (lf 97318390243469)) (node (lf 122609573945547) (lf 7896044232040197341236) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958059) (lf 8486484176279750525014) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 3473789) (lf 1153030366324899862) (lf 2214731791)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531272257522516036) (lf 963882476215304246) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 1144052852273938544) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 981879285692973100) (lf 12349374500) (lf 14563877015)) (node (lf 16980091061) (lf 126458199326806) (lf 16980091061) (lf 16980091061)) (node (lf 53332690034767) (lf 963872580610719802) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445881521099734106302) (lf 1022421580024102948) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413531813) (lf 1008908580172857402) (lf 13960151120) (lf 99517413531813)) (node (lf 7047028805) (lf 7896125292435443646508) (lf 7047028805) (lf 7047028805)) (node (lf 13134568226422340206660) (lf 1035940071998275660) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227943) (lf 1022439175163199568) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3375457) (lf 17181032462) (lf 1646727)) (node (lf 11879637135) (lf 125351842578439) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125265038) (lf 7896134304032744914996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315497005) (lf 117655798153302) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 12080701492) (lf 1044936278955327514) (lf 11879587985)) (node (lf 65424633159703) (lf 983094) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1008923970718318646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1022439170599796748) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 837768495663366196) (lf 846777896827060272) (lf 14698111123)) (node (lf 1441185969645944864) (lf 139653010145376) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140202833862871) (lf 8486484160886587736122) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 1022425978875985968) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 112159112495180) (lf 7969876248729490063420) (lf 1384489)) (node (lf 5302231115) (lf 963864884029325356) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 8412697195586731589710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 6493893502061884063756) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 855785093665898508) (lf 548883)) (node (lf 3959775267) (lf 7516880901) (lf 1153030369411907652) (lf 3959775267)) (node (lf 44535388872717) (lf 9298140892434703007788) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 1026938369496236116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3285391) (lf 1153024868632461332) (lf 10403029131)) (node (lf 7583703057) (lf 139646433427463) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573265) (lf 8486484157588052852788) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958095) (lf 1144034160576168026) (lf 1958095) (lf 1958095))) (node (node (lf 1220629) (lf 15301927012) (lf 12349341728) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 125358016593996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426865689) (lf 1144039658134208566) (lf 66526426865689) (lf 66526426865689)) (node (lf 208915598884924) (lf 1044959918052671508) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 1318945) (lf 112159112134710) (lf 1153035865627951152) (lf 1318945)) (node (lf 918844288368394372) (lf 7896017206044386557996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1585320401054597152) (lf 8412643151291691417676) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 17181925560) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3211601) (lf 81373390077966) (lf 1089541)) (node (lf 26941055082509) (lf 117656670634070) (lf 122059750096976) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 963869282075590708) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909355) (lf 1135032458745249876) (lf 909355) (lf 909355))) (node (node (lf 13758505101) (lf 3408249) (lf 891813891356016662) (lf 13758505101)) (node (lf 12148170915) (lf 11543642156) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 9372080995515052818484) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 1035953266674679908) (lf 2023669) (lf 2023669))) (node (node (lf 117657945956486) (lf 810742499852582956) (lf 118757993938976) (lf 117657945956486)) (node (lf 4094074925) (lf 14362001492) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844703002650) (lf 918836586618650682) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902398014) (lf 1022424878290599968) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 138547525812278) (lf 12752191550) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1135001672419295276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 981896876469731404) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 1022425980218163268) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3342681) (lf 855785093800116238) (lf 1368199)) (node (lf 103915460010125) (lf 123154362925152) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 837768494254080052) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 8412724221582542372950) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3383707) (lf 17181098006) (lf 3288473613)) (node (lf 103916265447573) (lf 138550545711156) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1035940071326974006) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1022398488668962828) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 94565516541957) (lf 107763145932836) (lf 12416458905)) (node (lf 4228341815) (lf 139652339056726) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701903) (lf 102262635135034) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304359002337) (lf 1022439172210409508) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526037914533249156) (lf 102263642062906) (lf 14497022040) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 8486421102795223040044) (lf 13490512069) (lf 13490512069)) (node (lf 128108474179749) (lf 1144026463994773580) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244331) (lf 15235481688) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1646725) (lf 3490145) (lf 1153003977911222292) (lf 1646725)) (node (lf 16040468623) (lf 1135032458745249797) (lf 16040468623) (lf 16040468623)) (node (lf 62127843434573) (lf 927840486801653812) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 9372081014206750490710) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 1105974) (lf 1153049058291286042) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 113262180548666) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881943) (lf 117655797940278) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440295513) (lf 1022405085873045518) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 981886983751221386) (lf 98964972666932) (lf 12349472816) (lf 981886983751221386)) (node (lf 97322144410151951708749891) (lf 138553766936676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612367) (lf 9371927876426256826426) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211529) (lf 103366441852988) (lf 3211529) (lf 3211529))) (node (node (lf 3288670245) (lf 1144026463994478599) (lf 114361826410556) (lf 3288670245)) (node (lf 5302214667) (lf 94565516869676) (lf 5302214667) (lf 5302214667)) (node (lf 8781695141208057757862) (lf 8412724217184495861838) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 7231790286609372577804) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 7674728317161321299980) (lf 1335429)) (node (lf 11611234467) (lf 9060679764) (lf 17181474884) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 9298167914032467279916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108541542600) (lf 1135024762163740756) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624270987) (lf 3457393) (lf 1153035863748902932) (lf 13624270987)) (node (lf 97318323159184) (lf 1144052852877934716) (lf 97318323159184) (lf 97318323159184)) (node (lf 8265082710607389065360) (lf 9371927873127721943092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 1026943867859796064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182981044251920580612) (lf 1106032) (lf 103364830920736) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 138552156323916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509769) (lf 138546787516470) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719037) (lf 15234940950) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15100813465) (lf 9060384822) (lf 127555160834096) (lf 15100813465)) (node (lf 1026932878649892996) (lf 810742498443296812) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345490641) (lf 981896874993287244) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 12617277500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3375445) (lf 7305586271203111387150) (lf 565253)) (node (lf 90673421238059478307651596) (lf 1008926172224684122) (lf 1153043564356943952) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1035926877187260468) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 1135033558256894036) (lf 614443) (lf 614443))) (node (node (lf 1215980696489771014) (lf 3506553) (lf 999900282413105174) (lf 1215980696489771014)) (node (lf 837768498751226002) (lf 12080037940) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 963872580610506806) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 1135032458745413732) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 837764092583575557) (lf 17181179936) (lf 2214797335)) (node (lf 103916399665325) (lf 15435874388) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245066907) (lf 7896134307331279798330) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953183) (lf 15235022880) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528894308389) (lf 918836587491065914) (lf 936856486981271620) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 8043618180232095678508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811043) (lf 1008918474234003532) (lf 811043) (lf 811043)) (node (lf 3359011) (lf 140752723673156) (lf 3359011) (lf 3359011)))) (node (node (node (lf 139269) (lf 3473755) (lf 1153024868229808142) (lf 139269)) (node (lf 8707709976289488486564) (lf 1135030260460388448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439694991) (lf 918833285667848244) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533805) (lf 8486529212276024311894) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 3506559) (lf 828750302701420570) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 13825065014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317923927) (lf 981897974504865846) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147495) (lf 1022408384273760268) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 94567060668460) (lf 936849888703545382) (lf 1269787)) (node (lf 17114325179) (lf 14630649946) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 8265105217603160948794) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249059040) (lf 1022420480646676518) (lf 17249059040) (lf 17249059040))) (node (node (lf 10846928731713944436742) (lf 1144016568860000314) (lf 15570763880) (lf 10846928731713944436742)) (node (lf 14027399365) (lf 9371864818334892130348) (lf 14027399365) (lf 14027399365)) (node (lf 8707908163813707907236) (lf 113257214541902) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 15235530846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3424613) (lf 7231862348601457147924) (lf 1384601)) (node (lf 12819161231) (lf 126452897808486) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434513) (lf 1008905279020630068) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 9298167939321234718810) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 13825531982) (lf 1153012774809681952) (lf 5570224147)) (node (lf 12416614552) (lf 123157785346106) (lf 12416614552) (lf 12416614552)) (node (lf 9076798002144061571222) (lf 1035947767908483126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307046488) (lf 1022431474152505358) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403094669) (lf 1026919680013271092) (lf 7305757426680649449520) (lf 10403094669)) (node (lf 13624729795) (lf 138553901154406) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479638) (lf 9298167921729048674362) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326217) (lf 124807724597316) (lf 3326217) (lf 3326217))) (node (node (lf 11879653543) (lf 113258758275150) (lf 127555966140476) (lf 11879653543)) (node (lf 13758980291) (lf 8043744281021662281772) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 1026933972255146062) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 1153002877862707212) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8560226075896518934540) (lf 1597575)) (node (lf 1532075) (lf 139646433132551) (lf 1153040265150922822) (lf 1532075)) (node (lf 112713566560397) (lf 9298194935630231552044) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108407095464) (lf 1144034160575987796) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1155085) (lf 3359091) (lf 1153049057888632852) (lf 1155085)) (node (lf 3557187619) (lf 112161729380396) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229187940496) (lf 9371954894725486215220) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312604388730732592) (lf 1035951067651424352) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 1106040) (lf 8560172043696106668064) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 119860592590926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123159866687640) (lf 1144052852273938486) (lf 123159866687640) (lf 123159866687640)) (node (lf 1153060609606975676) (lf 1022431474957811738) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2885984291) (lf 125353251864630) (lf 882808893406216252) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 918828887084285996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709622460577) (lf 112158239785036) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 140752723607612) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3490133) (lf 7674566188674247294990) (lf 1613957)) (node (lf 103915460059301) (lf 1135026961187028997) (lf 17181638744) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 1144013269854765108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941707) (lf 139646433362004) (lf 1941707) (lf 1941707))) (node (node (lf 13892706443) (lf 3375485) (lf 104463671476246) (lf 13892706443)) (node (lf 33538661720085) (lf 12080283700) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 1035930175722176566) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 1144040757645934694) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 927836090298646572) (lf 6936768495413189017636) (lf 5972959257)) (node (lf 139100906021037) (lf 17046683732) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126020317460381850) (lf 8486430117691059191866) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358756543) (lf 1022408385884373028) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414891845003001860) (lf 963872583764852794) (lf 972886383511928902) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 9297996777246626889772) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 8486529206778466173004) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 1022439174492110918) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3244383) (lf 114358739402766) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 1144037459715145824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 918833288083767348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 9371972927815693402198) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 11543085063) (lf 1153018271965249562) (lf 14026940559)) (node (lf 34638307680279) (lf 15033172022) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470487) (lf 7516880950) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800663) (lf 1022425976460066828) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064574753816586) (lf 1144008872278605868) (lf 1153035864956862502) (lf 1270064574753816586)) (node (lf 4228259873) (lf 125359358771296) (lf 4228259873) (lf 4228259873)) (node (lf 123710025195735) (lf 963872582892437562) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195139) (lf 1022435873809694758) (lf 3195139) (lf 3195139))) (node (node (lf 11342766243) (lf 112155823800327) (lf 140753059119208) (lf 11342766243)) (node (lf 15638077641) (lf 8412643133699505373228) (lf 15638077641) (lf 15638077641)) (node (lf 65427989127239) (lf 963883577471844430) (lf 65427989127239) (lf 65427989127239)) (node (lf 3391797) (lf 2097403) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3359079) (lf 846777894948012052) (lf 1138699)) (node (lf 1071961176731369614) (lf 138547391594608) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843418129) (lf 1135006070466052148) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735143) (lf 1026940569861783642) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 14362402902) (lf 96767761055776) (lf 12013707411)) (node (lf 34638710399003) (lf 12483231802) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 1144034160575987766) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 140754333843470) (lf 1007675) (lf 1007675))) (node (node (lf 12684894349) (lf 98964972961844) (lf 8191201142220318539824) (lf 12684894349)) (node (lf 55531042021443) (lf 17046683760) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 1026922977675739194) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 118759604838488) (lf 3260685) (lf 3260685))) (node (node (lf 12416524453) (lf 1144027564110495822) (lf 108864402407486) (lf 12416524453)) (node (lf 14698537163) (lf 963864886311043116) (lf 14698537163) (lf 14698537163)) (node (lf 66527500755017) (lf 1035941172046774350) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440961) (lf 7674566187574735667212) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286731) (lf 3490115) (lf 8560081960708442816524) (lf 286731)) (node (lf 1400875) (lf 126450682986501) (lf 17181425726) (lf 1400875)) (node (lf 1679437) (lf 8486484153190006341676) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 9372081009808703979598) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885902347) (lf 3391851) (lf 1044936278552674324) (lf 2885902347)) (node (lf 3288702993) (lf 138547391594616) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461164236816) (lf 9298122882434240004148) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958119) (lf 9298194960918998990938) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 15301640197) (lf 891813892027105312) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 117661435084876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882073) (lf 1035953265466703926) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 1022431474555158548) (lf 2072701) (lf 2072701))) (node (node (lf 103364831690892) (lf 102263507337270) (lf 1153030368069730352) (lf 103364831690892)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 1144016568390189114) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260687) (lf 17181376611) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3440975) (lf 17181016076) (lf 1597587)) (node (lf 26941055131685) (lf 1026938371845161046) (lf 1153049061244076102) (lf 26941055131685)) (node (lf 936861435992506508) (lf 837768490630168628) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909411) (lf 1035953265466703956) (lf 909411) (lf 909411))) (node (node (lf 9887797121270329483268) (lf 3539315) (lf 7305658333195195957270) (lf 9887797121270329483268)) (node (lf 3959840803) (lf 123156845821996) (lf 3959840803) (lf 3959840803)) (node (lf 5704933395) (lf 9298194940028278063156) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 1144037459111116896) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 17046741118) (lf 7969930276531855818784) (lf 118207768879251)) (node (lf 33539064504365) (lf 13825409102) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909905947) (lf 8412634134196832010298) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 124806919094304) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11476983971) (lf 8926462006) (lf 1044938479991849020) (lf 11476983971)) (node (lf 127007486173379) (lf 1008900880973873196) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153045214564909216) (lf 963882478497087564) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277083) (lf 1044959920871243838) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3211609) (lf 7674638246268285353998) (lf 581639)) (node (lf 103915728511117) (lf 1026943869403299936) (lf 17181769832) (lf 103915728511117)) (node (lf 114912858300559) (lf 8043618184630142189620) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859787) (lf 981902374027870294) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 3506557) (lf 8191291199919214952470) (lf 3288473615)) (node (lf 1387141674136010772) (lf 126455917625396) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1531272257522515988) (lf 981896874993221686) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9224480056518695862450) (lf 1144052852273938552) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 1008900880973791237) (lf 1044936279626416164) (lf 10805780629)) (node (lf 16980091053) (lf 14362214486) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701915) (lf 1008908577555513402) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099733975230) (lf 1022425978070679588) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229502117) (lf 1026922978548154426) (lf 999913478834339920) (lf 125906229502117)) (node (lf 5973352521) (lf 8043699245025388494892) (lf 5973352521) (lf 5973352521)) (node (lf 13134568226422340206628) (lf 1035940072535146572) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260711) (lf 1044959922079203408) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187973) (lf 3408225) (lf 1153043559927758862) (lf 1187973)) (node (lf 16040468647) (lf 125353386180708) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092016033906830) (lf 8043708256622689763380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1135024762163953750) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 442373) (lf 140749837647898) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 16912449590) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 1026938369496236086) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 1044959917515800588) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 918833288956182580) (lf 855785096081817648) (lf 12550627467)) (node (lf 175926021586976) (lf 126459138850916) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202833862863) (lf 981886980865081402) (lf 140202833862863) (lf 140202833862863)) (node (lf 3547567) (lf 1022431476434206768) (lf 3547567) (lf 3547567))) (node (node (lf 2751782949) (lf 1135019265209892940) (lf 107764756545596) (lf 2751782949)) (node (lf 6107537483) (lf 1008900880974118956) (lf 6107537483) (lf 6107537483)) (node (lf 131407143297191) (lf 981897975981359182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408183) (lf 7674485122781442850828) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 882806691430170636) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 8926396500) (lf 114362363281476) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 9371927868729675431980) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807456308923179341512744) (lf 1035945568885194836) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3375473) (lf 8191246162823429537812) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 139647037456504) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 981883682330198068) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 1144034160576233562) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801122323) (lf 15436144742) (lf 999900283084193824) (lf 46732801122323)) (node (lf 105016045559987) (lf 126457528238156) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769417) (lf 126451354222646) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065690684) (lf 1022405086409916438) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6509830169) (lf 113258623778870) (lf 118759067680816) (lf 6509830169)) (node (lf 8412634141899923931268) (lf 8043591158634331406380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 927853680941187148) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227925) (lf 1022425979681292348) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3244369) (lf 8191020979543525720078) (lf 106501)) (node (lf 33538393350157) (lf 117656804851798) (lf 127557308317776) (lf 33538393350157)) (node (lf 1062963875027648652) (lf 981883680853508148) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811083) (lf 1144039658134208596) (lf 811083) (lf 811083))) (node (node (lf 13758734477) (lf 3424633) (lf 936849887629803542) (lf 13758734477)) (node (lf 12148170899) (lf 11543707692) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 918836583665713206) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 9298194966416557129828) (lf 2056437) (lf 2056437))) (node (node (lf 117657878806662) (lf 810742499986800684) (lf 1153040262600785952) (lf 117657878806662)) (node (lf 8389107765) (lf 14630469716) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844702937114) (lf 9298077849736501100602) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544365527102) (lf 1022425977802244128) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894275619) (lf 139646903238710) (lf 999903583229689918) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1144008871808253996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827491) (lf 981896877006602316) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 1022431477776384068) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3359067) (lf 936849887092932622) (lf 1630343)) (node (lf 130304812884133) (lf 1135030259721961477) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945487) (lf 9297996781644673400884) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 1008923971792142422) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3408255) (lf 1153043560464629782) (lf 5435957261)) (node (lf 101716973625493) (lf 139650057355316) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721043) (lf 112158239719478) (lf 52232775721043) (lf 52232775721043)) (node (lf 138554908639412) (lf 1022399588180606988) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14563942553) (lf 94566926385196) (lf 17181212708) (lf 14563942553)) (node (lf 8523341883) (lf 123159932829786) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938767) (lf 1135009369000935482) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249059068) (lf 1044959919126413348) (lf 17249059068) (lf 17249059068))) (node (node (lf 8412526040113556504708) (lf 1135009369605242938) (lf 999917876880851032) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 918828889500385324) (lf 14027399367) (lf 14027399367)) (node (lf 134705543946405) (lf 1144026463994839116) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375405) (lf 1044959922616074328) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3514795) (lf 6493947549655459119124) (lf 1253521)) (node (lf 12819194023) (lf 1135032459349426276) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 9298086853637220974644) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484269) (lf 8412724223781565628506) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 12483338298) (lf 828752502127362080) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 12482936890) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 1135024762163740726) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264484952) (lf 1022407284896333838) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805797013) (lf 963869285229969460) (lf 999900284157935664) (lf 10805797013)) (node (lf 13356277955) (lf 139653278580836) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 8412724206189379584058) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227913) (lf 103366442049596) (lf 3227913) (lf 3227913))) (node (node (lf 7046766629) (lf 1144026464598868044) (lf 118759872987196) (lf 7046766629)) (node (lf 6107521091) (lf 94566053740588) (lf 6107521091) (lf 6107521091)) (node (lf 9076843046387410583718) (lf 1008919574282502222) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 7674512144379207122956) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 8560172032700990390284) (lf 1138823)) (node (lf 12550774955) (lf 138547391594580) (lf 114362497499206) (lf 12550774955)) (node (lf 12249124497688531337228) (lf 9371954890327439704108) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 128108541542568) (lf 1008926169741606996) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11476885643) (lf 3482023) (lf 1153040261795479572) (lf 11476885643)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 8412724202890844700724) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510992432) (lf 9298185957018279116896) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981059645284720644) (lf 983045) (lf 1153024869437767712) (lf 10182981059645284720644)) (node (lf 9224227824150620029082) (lf 139651667968076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509721) (lf 139646433361974) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224653501) (lf 1044959918186889238) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100813457) (lf 117656804573238) (lf 17181311024) (lf 15100813457)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 1008918473160163404) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 15235252284) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3391829) (lf 8191029986742780477454) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 1008926172358901850) (lf 1153049061915164752) (lf 90673421238057828838834188)) (node (lf 61029271347279) (lf 98963563135028) (lf 61029271347279) (lf 61029271347279)) (node (lf 109412288176133264657432618) (lf 1144040757645852756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593089371192508422) (lf 3539321) (lf 1044936278686892054) (lf 9961593089371192508422)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 981886979388424246) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1144039658134372452) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 837764097616855084) (lf 1153043561135718432) (lf 5972893719)) (node (lf 12685107381) (lf 917588) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331868874) (lf 8043708259921224646714) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358953151) (lf 1022439171941974048) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 55528894341157) (lf 927843783054671879) (lf 972885284000301124) (lf 55528894341157)) (node (lf 1646665) (lf 8264979109117012951084) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 1008918474770874444) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 1022431477910601798) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3490139) (lf 104463134605326) (lf 204817)) (node (lf 8707655931444491223180) (lf 1144037459110920197) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439662223) (lf 8043699249423435006004) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194637) (lf 1026938370301657174) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 3539327) (lf 828752501724708890) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 688182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1008919572671742006) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 124806918930444) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 1135001672419213317) (lf 12349390886) (lf 50031738707987)) (node (lf 17047216314) (lf 14630715482) (lf 17047216314) (lf 17047216314)) (node (lf 12913153249393756520526) (lf 8412679170193105797178) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 17249042656) (lf 1022421580158320678) (lf 17249042656) (lf 17249042656))) (node (node (lf 10847144904496058220550) (lf 1144016568389681159) (lf 2097336) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 7896134299634698403884) (lf 14564270277) (lf 14564270277)) (node (lf 9003056068993060733092) (lf 113257751412814) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 15571116136) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646745) (lf 3457381) (lf 828759098391920660) (lf 1646745)) (node (lf 855780697633505422) (lf 126452897874022) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750395977) (lf 1026919677798547508) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211047) (lf 9371954915616207143002) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 1089620) (lf 828759099197227040) (lf 5570256915)) (node (lf 12416516248) (lf 125356808634426) (lf 12416516248) (lf 12416516248)) (node (lf 9076770979996205891734) (lf 119854284357686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 1022435872199081998) (lf 1024123) (lf 1024123))) (node (node (lf 12684845205) (lf 1035926879268028468) (lf 7674692308155511570480) (lf 12684845205)) (node (lf 14161600707) (lf 139653412798566) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479630) (lf 9371954898024021098554) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178765) (lf 124808529903696) (lf 3178765) (lf 3178765))) (node (node (lf 12416524455) (lf 113258758340686) (lf 17181409340) (lf 12416524455)) (node (lf 14698520779) (lf 8265105209906579554348) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 1026933972792016974) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 8191029985643268849676) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1153035863212032012) (lf 1204363)) (node (lf 1400971) (lf 139647037456468) (lf 122059079008326) (lf 1400971)) (node (lf 114912724033677) (lf 9371981911925203976236) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 1026943867054456916) (lf 909421) (lf 909421))) (node (node (lf 42334217707533) (lf 3391859) (lf 6493947550754970746902) (lf 42334217707533)) (node (lf 3557187603) (lf 113261241024556) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1026919678603984948) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 9298194964217533874272) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 16912449541) (lf 7674737335355692335136) (lf 1237015)) (node (lf 1548349) (lf 123159127523406) (lf 1548349) (lf 1548349)) (node (lf 119311374549144) (lf 7600977394952135344186) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609606910140) (lf 1044959918455324698) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 87650737709102135901454371) (lf 125353386082358) (lf 936852088934760508) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 927836086473244716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441441) (lf 1144026463994544204) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326231) (lf 1022425979815510078) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3539285) (lf 8191075022739054264334) (lf 1105927)) (node (lf 95119232770189) (lf 1135026961925505114) (lf 1153043564893814872) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 7527109350565335220276) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941675) (lf 139646433427540) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 3391869) (lf 107762206408726) (lf 927820697673220230)) (node (lf 1387141674136125476) (lf 117659824472116) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 48933972369429) (lf 102262098051126) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 1135033558257041510) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 94566926155820) (lf 846777896021753892) (lf 10268893333)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 927843785336537146) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204310257855) (lf 1022413883442593828) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99517413499043) (lf 963872583899070522) (lf 999907981276201030) (lf 99517413499043)) (node (lf 7047028807) (lf 9371783753541599313964) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 1026932872743518284) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1044959921408114758) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3277151) (lf 8560226076996030562318) (lf 1187975)) (node (lf 12819243179) (lf 1035953267547095140) (lf 12819243179) (lf 12819243179)) (node (lf 8191291231262545068174) (lf 9298077846437966217268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693613) (lf 1035945569556414550) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 11543830572) (lf 891813891624452122) (lf 10805715085)) (node (lf 30239992635415) (lf 15301640246) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907527) (lf 8053751862) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800631) (lf 1022431474018287628) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064576834265106) (lf 1144008872412823596) (lf 1153040263003439142) (lf 1270064576834265106)) (node (lf 4094042145) (lf 15033303136) (lf 4094042145) (lf 4094042145)) (node (lf 123710025195727) (lf 9298122885732774887482) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 15235072038) (lf 3227907) (lf 3227907))) (node (node (lf 15503532199) (lf 1026932874152804428) (lf 7969849227131725791292) (lf 15503532199)) (node (lf 15638143177) (lf 8486430109994477797420) (lf 15638143177) (lf 15638143177)) (node (lf 65427989127207) (lf 963883578008715342) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424565) (lf 1044959923018727518) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3457383) (lf 882806691967041556) (lf 1006739467)) (node (lf 1071961176731336846) (lf 138547525812336) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192777) (lf 1144013269855010868) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927759) (lf 9298185953719744233562) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 14630469637) (lf 8191147090228696973344) (lf 14161191059)) (node (lf 33539064487963) (lf 138550948364346) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332287348821) (lf 1026943867054456886) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 1022399588717477908) (lf 2072827) (lf 2072827))) (node (node (lf 12684796045) (lf 1135006070465789957) (lf 8560136023695180660784) (lf 12684796045)) (node (lf 46734412161093) (lf 16912449656) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 9371972912422530613306) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326221) (lf 1507427) (lf 3326221) (lf 3326221))) (node (node (lf 15637749925) (lf 117656804573268) (lf 114361960628286) (lf 15637749925)) (node (lf 13893197963) (lf 9298122878036193493036) (lf 13893197963) (lf 13893197963)) (node (lf 66527500754985) (lf 9298194954321929224270) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473729) (lf 1153009474932572172) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548875) (lf 3195205) (lf 1153018271025725452) (lf 548875)) (node (lf 3020251171) (lf 126450682986503) (lf 7674737355146901635140) (lf 3020251171)) (node (lf 44535388921869) (lf 981879284283686956) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 981902372551442516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5033385995) (lf 3457387) (lf 140749837598740) (lf 5033385995)) (node (lf 7583703085) (lf 138547525812344) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573325) (lf 8265123228703135580212) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 119854821408858) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 15301910628) (lf 936849888300892192) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 119860458373196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 125351842578486) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915598884972) (lf 1022435872601735188) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 103364428988556) (lf 102258474139655) (lf 114361021104176) (lf 103364428988556)) (node (lf 125907840311491) (lf 7600869300864496861228) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315872) (lf 9372080998813587701818) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326223) (lf 17181728952) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3457359) (lf 1153049057351761932) (lf 1597603)) (node (lf 24741897609229) (lf 1035945570965700694) (lf 118761215164496) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 918833285130797108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 125351842578516) (lf 1007727) (lf 1007727))) (node (node (lf 13758472331) (lf 3252619) (lf 1153012774138593302) (lf 13758472331)) (node (lf 3959840787) (lf 125355869110316) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 1144013269855240244) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 9372081019704308629600) (lf 679987) (lf 679987))) (node (node (lf 83573018345606) (lf 17046683655) (lf 114359947362336) (lf 83573018345606)) (node (lf 68723570860085) (lf 138552290541646) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909840411) (lf 8486421110491804434490) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 1022420480244023328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013854883) (lf 9060679734) (lf 140750106329148) (lf 12013854883)) (node (lf 127008023044291) (lf 1035922479140749356) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214564843680) (lf 9371909871923351961676) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293467) (lf 140750239850558) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1171591) (lf 3277145) (lf 1153018271159943182) (lf 1171591)) (node (lf 130304812916909) (lf 123152819290117) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945543) (lf 8264979113515059462196) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859755) (lf 981902374564741206) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 3539325) (lf 1153035863883120662) (lf 5435957263)) (node (lf 99517816152213) (lf 12080513076) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1008918473160097846) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549861) (lf 127558583541864) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 1008900880973791239) (lf 140749837729828) (lf 12416393365)) (node (lf 1135011022429913260) (lf 14362280022) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690001999) (lf 1026922976333430842) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445881521099197104318) (lf 1022435873675477028) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6641602578041397330052) (lf 102263507779642) (lf 1044949475108126800) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 8265060173910305767468) (lf 7047094345) (lf 7047094345)) (node (lf 13134568224772871192612) (lf 9371981929517390020684) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309863) (lf 140752723771472) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3440993) (lf 1153049057485979662) (lf 1253509)) (node (lf 12819243151) (lf 125353252028516) (lf 12819243151) (lf 12819243151)) (node (lf 1712209) (lf 8265069185507607035956) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1144031961552912470) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1089590) (lf 1153035864151556122) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 17046683702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881991) (lf 1035945568885194806) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 140754333827084) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111115) (lf 927840488210939956) (lf 882806693846089776) (lf 14698111115)) (node (lf 175925887369248) (lf 15301738596) (lf 175925887369248) (lf 175925887369248)) (node (lf 122610245099727) (lf 981886981401952314) (lf 122610245099727) (lf 122610245099727)) (node (lf 3383707) (lf 1022435874480783408) (lf 3383707) (lf 3383707))) (node (node (lf 3288670247) (lf 1135019265344110668) (lf 1153030368875036732) (lf 3288670247)) (node (lf 5302214723) (lf 1026915279752036396) (lf 5302214723) (lf 5302214723)) (node (lf 9076870068535266394310) (lf 981897976518230094) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 1152999579327774732) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 12349177868) (lf 1138821)) (node (lf 10994520700901422022666) (lf 9060614228) (lf 8560226106682844512324) (lf 10994520700901422022666)) (node (lf 12248998395249496195084) (lf 8412724198492798189612) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 108807751488355205353373736) (lf 117655261069396) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624254603) (lf 3408241) (lf 1153030366190682132) (lf 13624254603)) (node (lf 11879686313) (lf 1144052852743716988) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556881) (lf 981883682867068980) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 9372081016405773746266) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 917509) (lf 1044936279357980704) (lf 46732801155093)) (node (lf 105016045559963) (lf 13691125836) (lf 105016045559963) (lf 105016045559963)) (node (lf 103971162662587912732344344) (lf 126451891093558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436586065690684) (lf 1022431474689376278) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6509830161) (lf 113258757996598) (lf 1153040263674527792) (lf 6509830161)) (node (lf 1026930679425286276) (lf 8264952087519248678956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490649) (lf 927853681478058060) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 1022431477239513148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3260753) (lf 1153002877996924942) (lf 172037)) (node (lf 33538124849165) (lf 1135024762902249558) (lf 17181573200) (lf 33538124849165)) (node (lf 1695823) (lf 1008905279020384308) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 126451354222676) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 972878684648833046) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 138550008840236) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 927843783054671926) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 9371981942711529554020) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 94566925910060) (lf 122056528871456) (lf 1253401)) (node (lf 8389107757) (lf 15033172052) (lf 8389107757) (lf 8389107757)) (node (lf 12765696388194831515674) (lf 9371864826031473524794) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 115457101795695841518534718) (lf 1022431475360464928) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 139646432886791) (lf 1044939579503476798) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 837764094328520748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 9371927886321861476428) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 15235317828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 139271) (lf 3391835) (lf 12349194254) (lf 139271)) (node (lf 130304812884109) (lf 1135030260326170720) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 9371783757939645825076) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 9298167937122211463254) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3441023) (lf 1153049058022850582) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 12482723894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587159) (lf 1144026463994478646) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 1022401787203895308) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 94567060602924) (lf 1153049058962374692) (lf 14564139161)) (node (lf 8523341879) (lf 125358956118106) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 1144016568389894202) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304291885280) (lf 140752723410980) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8412526040113757855876) (lf 1135009369739460666) (lf 140751985377368) (lf 8412526040113757855876)) (node (lf 14564270279) (lf 918828890037256236) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229124) (lf 9372081008709192351820) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391789) (lf 140751984681048) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3375461) (lf 828750302298767380) (lf 1384593)) (node (lf 11476983951) (lf 1144039658604183652) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434569) (lf 963869282075836468) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906480301) (lf 1008926170815397978) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 12483354682) (lf 1153011675298037792) (lf 1812127763)) (node (lf 101716906541208) (lf 117660227125306) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571270) (lf 1008926169741606966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716307161192) (lf 1022413881966198798) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805797005) (lf 981883683739484212) (lf 1044936280431722544) (lf 10805797005)) (node (lf 13624713411) (lf 15435956326) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194702) (lf 8486511182484352008250) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260681) (lf 104465953480766) (lf 3260681) (lf 3260681))) (node (node (lf 7046832169) (lf 1026933973798649934) (lf 1153040264479834172) (lf 7046832169)) (node (lf 6107521035) (lf 1135001672419541036) (lf 6107521035) (lf 6107521035)) (node (lf 9076870067985174806694) (lf 9298167932724164952142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 7969660049559096819724) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1153030365653811212) (lf 1204359)) (node (lf 11611234443) (lf 138547525812308) (lf 8560226107782356140102) (lf 11611234443)) (node (lf 114912724082885) (lf 9371972904725949218860) (lf 114912724082885) (lf 114912724082885)) (node (lf 1049465172316979368) (lf 1035947767908483156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624369291) (lf 3506545) (lf 127553281785876) (lf 13624369291)) (node (lf 3691421747) (lf 11543167020) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 1008905280094470196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312605488510795824) (lf 9371972933313251541088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925139) (lf 1089656) (lf 104464342564896) (lf 12147925139)) (node (lf 9224227824150619963546) (lf 13825114190) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123159866687688) (lf 138546787582006) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606975724) (lf 1022407285701640218) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123156108083344) (lf 119855693643830) (lf 1153049059767681072) (lf 123156108083344)) (node (lf 56630687948871) (lf 9371756731943835041836) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345490593) (lf 1026932871938080844) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227927) (lf 1044959920737026108) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3424597) (lf 6493974567954688507918) (lf 1220741)) (node (lf 103915728511147) (lf 1026940570734198874) (lf 122060286967896) (lf 103915728511147)) (node (lf 52232238784527) (lf 98964100005940) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 8053981268) (lf 1958125) (lf 1958125))) (node (node (lf 1216014781417381894) (lf 3187075) (lf 140749837615126) (lf 1216014781417381894)) (node (lf 33538661834773) (lf 112162266251316) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569875) (lf 1008908577555300406) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 9372081021903331885156) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 837764092583575559) (lf 1153049058693939232) (lf 2214797333)) (node (lf 139100906021045) (lf 983124) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126021967331868826) (lf 8265069188806141919290) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358887647) (lf 1044959918857977888) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88253503491431971867082756) (lf 102263507550266) (lf 13154844740) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 8486340038001930223660) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 9298167931624653324364) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 1022435875957178438) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3539291) (lf 108861181181966) (lf 335889)) (node (lf 8707709976289488486540) (lf 1144037459580928096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 8265060178308352278580) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194605) (lf 1026938370838528086) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 9060614149) (lf 828759098794573850) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 14362001462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1026933971449659446) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 1022420478901846028) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707979) (lf 1135001673023848492) (lf 1044936279760633894) (lf 50031738707979)) (node (lf 4228358193) (lf 138553095848026) (lf 4228358193) (lf 4228358193)) (node (lf 12913288357932669026390) (lf 8486466146488078221370) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3162371) (lf 1022424878693253158) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 1144016568994218042) (lf 1044957171689521246) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 8043708252224643252268) (lf 15638012101) (lf 15638012101)) (node (lf 9003074083391570215076) (lf 8043744299713359953998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 2097251) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646761) (lf 3506533) (lf 96766955749396) (lf 1646761)) (node (lf 1071961176731369638) (lf 1135033558995271782) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843418185) (lf 1035926877187506228) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523751535) (lf 8486529214475047567450) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 688135) (lf 6936768493214165762080) (lf 10134659219)) (node (lf 101716906541208) (lf 126456320278586) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061472918) (lf 119854821228598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 15234875406) (lf 1040507) (lf 1040507))) (node (node (lf 12684845197) (lf 98964972896308) (lf 7969840213335401267248) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 983152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621446862) (lf 8486529196882861523002) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195149) (lf 118759604641880) (lf 3195149) (lf 3195149))) (node (node (lf 15637749927) (lf 1135020364117164037) (lf 1153043563014766652) (lf 15637749927)) (node (lf 13758980235) (lf 8412679162496524402732) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 9298185947122674466894) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 828747003226963980) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 118756651761676) (lf 1335435)) (node (lf 12550758563) (lf 1008923973201428566) (lf 127556637229126) (lf 12550758563)) (node (lf 130306155323533) (lf 1144008871808729132) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 123152819290196) (lf 893027) (lf 893027))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 828747003898052630) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 11543412780) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 9371972909123995729972) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 123153356292192) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 16912523388) (lf 7969885240535582031904) (lf 10256632912558071889926)) (node (lf 4094124085) (lf 125358150811726) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905540248) (lf 7896125300132025040954) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 1022407286104293408) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11208532131) (lf 126452897726518) (lf 972880885953790012) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 94563637575724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345375905) (lf 8412679180088710447180) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162395) (lf 1022431477373730878) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3359063) (lf 1153009475066789902) (lf 122887)) (node (lf 103915460059277) (lf 1144034161180262490) (lf 1153049062452035672) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 7600896326860307644468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 1144052852273938516) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3416479) (lf 8191246163922941165590) (lf 1187857)) (node (lf 1387141674136125460) (lf 119858847760436) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 46734814781461) (lf 927853678659469366) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 9372081023002843512934) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 94567060373548) (lf 855785095276511268) (lf 10805780631)) (node (lf 12685058221) (lf 123159664394326) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 927843785873408058) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 124806919127076) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 1008908577555300357) (lf 140750777417798) (lf 125905692565667)) (node (lf 5436416069) (lf 7600977387255553949740) (lf 5436416069) (lf 5436416069)) (node (lf 59930430971941) (lf 1026932873280389196) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326245) (lf 1022435876628267088) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253511) (lf 3318163) (lf 1153035863346249742) (lf 1253511)) (node (lf 11879669903) (lf 1035953267681312868) (lf 11879669903) (lf 11879669903)) (node (lf 8781587041621250719886) (lf 9371864822732938641460) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 1035945570093285462) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 12080021509) (lf 936849887898239002) (lf 11879456909)) (node (lf 34638307581975) (lf 15435874358) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 139646433132598) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 1022435872064864268) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265098) (lf 98964972421172) (lf 122056931524646) (lf 1270064576834265098)) (node (lf 175926021685296) (lf 15033368672) (lf 175926021685296) (lf 175926021685296)) (node (lf 140202833862875) (lf 8265123232001670463546) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 1022439172344627238) (lf 3260675) (lf 3260675))) (node (node (lf 15503515811) (lf 112159112429644) (lf 1153025970828460092) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 927836088755142700) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 9298122896727891165262) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 140753059471464) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1812045835) (lf 3309929) (lf 936849887495585812) (lf 1812045835)) (node (lf 1071961176328683662) (lf 139646433361925) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553310987325458780586000) (lf 8043744285419708792884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 9371972930014716657754) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 14630469639) (lf 1153018272367902752) (lf 10403111059)) (node (lf 34638576115739) (lf 139650460008506) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882133) (lf 123152819290166) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 1022405086275698708) (lf 2089211) (lf 2089211))) (node (node (lf 846764701211852940) (lf 1135006071070359604) (lf 1153024870511509552) (lf 846764701211852940)) (node (lf 55531042054213) (lf 17046683768) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 1135009369001164858) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 1859768) (lf 3162383) (lf 3162383))) (node (node (lf 12416589993) (lf 125351037140997) (lf 118760007204926) (lf 12416589993)) (node (lf 14698504387) (lf 9371909854331165917228) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 113257751642190) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 828753600296828940) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p35806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa29cec327065224b23b7c76f00b54e260c893890f2d4e6e422878b91721e2a9ccc05b013e4e5e9c3876aa72b03ac09047778286049a0afc15f0eed4e4e1d78464a723011c025827898730a6414f8c38a71f0ba446787e7915e1f9a9c6c8af113f227c35447db917e1f6a9c5c7a90eff22dc3bf5389914e1eb2415c82b270f22e43bb538580821e54090538386f2130a9c0c05b03721edc3b5476f8ede044c445878ea563016c9588846a6ff1db4453882ca6fb011c13f47b9914e1ee29bdc0db00f14946928835ea6f3053c03c5317a62e494a9bbc7010d0e0fec3a486b70a694d9638085390a6e19049b25375a6a614ec32684b7096a085c9b9c21300514dc6072819700ea126292dc33924b54dbe15882af25e94c0e37f868926051fce3f9880110ad4db637f86e50d021d0a99fc6fb06a221aa941d28310994b66071819691074cfc3a14841915e210231ac6350d264b64441536b90021fca43ec89510f94af637d83512579232646487e90e531bdc39486a106054da64328586a6cf4a2445d53658d6e1d229b1c6fb06964af29b0c4a70a8214a29afc0e709364d7603b8292a6b71c0c38c86b306254d6645f88649043232c41053578db219ec393535581b202f29a9c6450d7e14ea9a8c3970bc14d3e30a934d83fe0bda9a5c3f108454d26381924b0632493415782b125ed1e7e45b879ea68f1ebc9a2d2b100b5492e381864b043e0884925534383fa18629a0c70306a61d1a3b3c7670f994cfe35c8312a67b19dc3934887910e18d299dc71b0d6214d299cc6e70e814cde37a86db0e554cce38193330a6d4cd638181690a7214dc32593338d860c6a3b0c76111794cc62358696a5ab1be432f92d4a65f1d9c996c8bb0e114cae10d864ca653054c993c70304360d4c34487490d720c6a992c7050e994c8e381821b06a61a2418986b90e914c8610d8339263f19bc0568256a63b232c426472d8dee1cb298dc67f0e5949e63819278a63322f445f87f890d71b74395484f8dea232446687670ec222ec42793188ec71d8c43553198a5a4c5e3108706a62b03fc096451b89fa138a28bc51700ea146a989c65f261d13de3e6823289e313dc35b84f0a6230ff41fc8028a61f1bdc383930da5864c22985c3a90dd217bc1398464a6131bdc36c867b0e514c1e2db868307521ba42f7530587e24b5a388c65f0e214c0e1a98742a60307dc0f885d0a5ff1d9c441863490ab1d8c42a52fd8cbe4bee2a886f70e0e22ec3b3884d119249ca97cc8bf109d4bde20083ff00514bd61fb83f300514bce2358410a5e31c9c24bc497109d4bbe19d866d04a54bb63378339257d4bae14386948bc717cc2f152e98b7216ec01452e78db6154c39352e59186206e44a881aa5c719ac38e52e1a576104a96fc69525bb22f445f888e8eb31d643bf80b4a5b7493c44652d99196223296bc66f25554b56464876711761c1a969c67725a31bdc39452cf850e1a5a966c6670c994b2e2da86c70cca1742964c21b04f54b1e2da866925554b160568254a5874ad446442f385e618d2960c63510a6225444352bf815a096295ec29f06051c9e37b8726a57721344658816a573053c17b52b7909a4ad646588baa56703dc08d52b191161dba957c36d07590b6601c81f1033e072a167c2cf0d660b62892c78b02bf22e43d5415d895e14da07ec15f0006057207dc0fd01f61b1288fc2a9062511261e684490929447688e911f0772449288ec3bb078a44722f2c5b70bca1932956c19f03914486026837307e20eaa88dd2ab0c9a1c040b55119a23244841db911aa2330ef41e19118a48f491c95683b1075e111c1b68422a55b0f2c1e68422a48f113c92352ab8e06085432652a98d064a9e1f8864ca543084495052a58d120d52951c2110cde0fd432652a18d0a09e294fd1370d2244a294ec245052543f687e873b21fd4a662db86ff0dca1b1294bc17902f60b5a3dbc8b90f6d06ee0259296800b07c494c4001800a00040db865d03754a6e0a58196a533012c0cf81e0a52f07840098078901722dc4055295891a01e2949c6fd0cca1b1c38c529187b601e2387d2910e1e22ec3b387e911360c0c31786a8a523187c31186a906064a3e44f88af0fd94a3603685189113207431a876311114a2e3458464a513232c3f452878dee0a7c36e830b24d61ca2942d2710b094a0e4658862892f1d844664491892201c424b528188d20f8c2085249a49214f2932c5ad0cba499293fc2a905ad49f642684a107021d9c41984c2a4f713f42c245cf8b6a173a93cc315062e1acc31e871ea4ef1e5c4538782a4eb1c041fa853aa4e71bdc33f83e90e4e1a7c29447ff8dfa19ac1fa871f0d6214ea3b2c7650ffd49c69278862a4df1c04257856707f614d2936c701095e159c1fd853ca4cf198419887088fd71bdc9338767117649843f58761119a1cb430e8708a4d72334934c8bf0fd5499e37b87e911920c14350872aa4cb06d42e3526388d21612930c3070c461c2292fc3d70c31497637b884d109e1d9c3b088bb119a1c1c30e8726a4b7085418b52598be21bba442c5070de10bce45f888485e30bcc03982f0a4af0abc0f052558a021b5437852538df2128429452518fee493e46588c88e1b1984197870ca49b14ec3618318a49714ec924c4b5096e00a2923c3730765185603680730525184e30980770c29) (ReplayFast.packedGroup 6 0xe04a0bc4fd282b127c26154138f261d7aa08c6c70b9d503e0489354a81b024405e540b8c761c5aa04c48707e2116aa03c3e5110150163449338a8071a243a354018b864ffe26193fd907621da9fdc65f0e0d4fe632f93e927ef4adc38353f587f614d29f9c68726714fc62838584a7df139c28f53ed8ec616129f5c66b0e2d4fa625393e787ca14a29f1c6870aca1d029e8c1f9039d4eae1f48528a747130c9cac83710a14e4e07f8126a6eb141c376536187ca14b29a8c4f109de12cc093533b8ab612bc29a53178702170a985c2010c314afe3438740904b209442084e088bb190422e515da2ba177c90d52b586da0eba94ec7570ebd4a1e27f86eca4e70f9492952618d064c2a926c04527c5492601693aaa48f1c049ba48cb8dea1c3a45fc5b527a122e600a9392916f1bd498b48af8e024922456c6f524c1229e36f9350914b1c0499d48838dfe220a451c04d248d2286381924c91371544939489586a24a1a449c0412729222e2d793a2910f1bdc95a48818df24d82386c6f50e1921ee33792be90d71bdc435487181be4a72183c6fb060d170e2d685c2822300bc08845e18b5e17820dcc031037106de01881b6870b00cc1c2438380660e0a051c02d0145027e016809e814300b405040a5805a0292091c041024504860208120823f010408f40b3807e02ca05ac03f0169075602181d483af010c0eb41d38086074a08ac02f0229076602181d8822700bc089439b808a0e6a1cec04507390e660228398873f01141cf472b8dee1caa3e7c8bf0f9d20d645f883490db22fc43847b391961eca3b9c8cb0ee50676465819c907f232c43d482f919620fa3f1c8cb0fc50036445800c8f8b222c3e247bb91161eea3bdc88b0ef51f5644587d48f0b222c3c24811911620ba407c88b10211d76453875c8f87229c3e14797914e1e5a3c6c8a70f192006453880e8fc320043f0436b90da0daa41dc86d10752076436881c90ff22544434873912a224a430c8af11591f7645787dc906f22bc41b485f915e21ca3fac7f510c120263fa880890b31fd4440484b8fea212a418c7f5106120563fa8814900f217c43f47d790be1f5a3e3c85f0f8d1ef642f87bc8eb722e43ad48059172201a3d0c8b90f41083e45b820e8eaf22dc3ab4803916e21623e0c8b70f811aa645286a88f97228c35447c991421aa23d9c89b0d510dae402836a8ee7200c1b5420f8f92083a3b8c7cb041d06763d9819c80b71dcc02d476b8ee2016a3b4c76b00b51d7e3b4805a801b1d7c006475d8eba00323adc75b00194f961c0865b0826026c12c81ab0b8d178e33a85af0bc54c6e37b931a86071bec181430b8df60c2a182c6fb06090c2637d83088e0f1bd4383472f8dee1cba296c6f90a5914c637c85308a531be4294452b8df214aa297c6f90a5d17162d685c48b8f16b42e353db809a4f6a049c04701251dde0248776a6ab011c9aa525b8e06496a9bbc56b26ed4d063449340a6731bfc99c53018b6a4c02959c03725654abe02692aea5df0854977531580924c52971c6fd25c54b9e33f92e682bb1c040ae511f8e06447a956c1f12559078602581e0875f01341d743b3809a0eca1d6c04d07590eae02683aa876301341d847458dfe1d123a1c6ff0e851d1e37f87468e831bfc3a047498dfe1d220e4c0390391495e02592568a731c0429c45378e0214da18dc703063514f6380853c8a6b1c0429a453b8e0214ea38dc6fd0e3506a62dd81a886ef16e41bb45ef8b6e17ba094c049025104b6024812c8257012409540bd808e02f2057c035015d046e01b811a824f012409345d18b6a17422eac5b50ba917b62db85ec8bd716dc2f545e98b6e17a22f3c5b70bcd071e01c81c6839f00e40e741cb8072072a0e6c03903990e3601d838c871700ec1c5439180760e421c7c03b071d0e4e01d839286271c0c18943158e060c5218bc703062d0c663818318a4cf1bd493345d38b6a174a2ebc5b50bad1c7e37e871e8e3b1bf438e47198dfa1c6238bc6fd0e2d11160238444a7b31bd49ec535980724d629a9c70126a51d5e3ab800ca7c70ee49bf53e18c8e088410f86c527bf12c42598028803b009400e8402a7bb06240c1808b015d111606d844501254f6e22083730759024e04980bca7b31be437d8d68a7af19740da8230a7ab2d842a28b56a7a7013427853d18b76191c0e58254a79f16b42d78eaca79b0f8c234843ea72700841fe9392a797085419c816f04ad4f261f88460a6b3018400c81caa65f1bd499748c9a49e21ba45ed35911791fa637a88c88ecf1d9c3f4532d8cb21bd499653c78cb21c2637a8708a78b1f7c3e9c8950fa54f0e1a7892ea7830fa492953bf8f3e05629dec34f26191c2e37a870aa77708dc32652b5894e153c29548c98e124ad44644827912a209a9dcc54f0e4d4cbe99787e8a61b1bd4986870889cb139436253b5836a4ed29dbc29905794ed632e85ad06560a5c2e293b3857a21d643a88950fbd4ec6104832126c51f4643988af0fa14ebe14b82e6913f22bc24e889ea51f4a3c35453ad83ca3d829cbd39700b54eae02d939701494ea694487f6909b213446588630b094e9e95d840ca74b225443a4759807e1d6205bc03f016d4e8e33d85e08edb229c3b6805a8f6320c40c887f50f614dfe241937f00b54e8643988af11814e7e4218793916e1e4a44ec8bf113a)) (q (ReplayFast.packedGroup 6 0x1d1c13090f32146147c0a79110a14701d41ee83cf025644dc89190a30bbe576e26f8b42abb3037c79c947b0dfe1a243a3826104ba43ccad7849b07b60f341ec9137224644b42ef84d11685575ead7849aaba75714ae9818f21fe3ff406095d5207d574eae995d5204a567c83155d58d12099c3a355d3ab8a50142bd90ff0afe145c8c754bb829a52ecae455c5ab8a50142bd8517248648bc2be923aa7931a1c9e455d18c6e190421455c5a80a1bfc2bd80e52b8a1a1c95f86b5032e01d4039814d09360fc4ae695d105264652ae8c2872476573eae785070a022f8aae7cbed09fa2feaae6c66f2a11572e4048790ab93053428f55c78be6397aae2c57b26e1570e3fb8360a70300c42fc85f327011ede3db81b8ab8347242c091d8814701f405187750efe02caadfc07700de1262adec57f239d1d660418758a5bf194c96f55bb877a1db2adcd4f5263256de329832d0e1156d631d864b04a556ce33695b18d921c7aad7c419083e1932ac5c68b08c1035606a958aab5b041436255ab81d6044a0d1c1a3039556a622583b0ab4f132c28c45cb8b960e3aacfc07d2b3d56969c38780aa930444aa48120ab470ea430c559f816a567c3c055a181de056c09087970f45567e9c380a0ab3b01fc04f815b0f3e1dd2acdc08901aa02f2394d24f25121ca2accc6fb2b2e21fc3f788d10e51565e34e86a52b2b4b449358302ab2707e40e552dfa5be1c1aac8d3112a8d563e16982d703f60722ac6c297057955b6099956d01de1e0c3cb8120989b31341908b9497770cac18f8bbaab170224057558987e251d2ac3c4af09e5561626188351155560e43086eeab03129c24f8e18aaff2ed41978d72aafb1b54280854109c155ee30e92d0aaf31be437b8e8caaef1b5c36a8cecaaeb1bc4ab9c7b3115155c614f88caaadf031406190f8aadb020c05a556b81a2031c81b5073805e00cc0189072aad30f147e25567828e0b5a307c76b100e183a70dc4a7093e386aab2d0fb231a160c8c3556380ea0bd295ac3cb2569558636c93092872557e43088ceaabb090c0e4555b871e108aaacc6590cc22fdaaabc32f06460cb45c15555807600d4213552f842a54bcaa9c6b30631554624f87b2aa9f127c262554d827e04aaaa5c1112a931e2c3ca55478d061932aa2c7dd057d550e10d94f8aa8307b49a2553f86a6086c98186b9063554f632d94feaa770a6418f8304aa73086c18d553787ca104aa9acc971d2606d460855338da21caaa98c153063152fe1a994bea7c34f84189552f8cda0cec38c552d81fe04a2a95c69f0c5214a2a94c29705d1549e10a83390625549646988c50e5a187438355239a7a11a469448ad864622b2a90c66d0e31547e36894f2aa3b1b2493f551b83561712a8cc6830dd20ea42f3551787ba186aa8ac1b50b89544e14b938ca9831b2438c4883a982220c38c55118da64e32a87c6230e1154361088256aa1716d436586c4aa130844326550781920292a82c1b50579540e250852aaa031a241a98748a9ff0e042e354fd838a0b5aa7dc3350552523aa7cc335223d0c5619a8314a9ef0aa49f0911ea9eb0cb41b054f38e0e4b0c39554f1a7c20c62a77c6e90d8951fe24383f10d0651faa76c6670d96173aa75c62d0a5153a60448028a9cf1ba42f74ec18dba1b5c76054d1853e5342a72c65f2841538e0e285d0a9c31ba42f454df8b5e1b849c6431585520c52a6ec84f0e55536e2f885e89b1b0fa41f28d8ca9b3218437854d785024c82a6ac07729a701cc290451b893e146aa68c2971895533e3258256a99b129c2508e0ea9970a7c18254c9828604aaa63c7e10d5153161f88570a98717c42e848838c6e18f444154c18d561acc3a18643062552fe344821b110552f60a68521297701c40cb54b982960bd2a5bc1c510f552d6036849aa9670aa416954b18dce1d22a1bc339286d52be126864ca95b04fc09354ab838a52a633485d6a94f01b429054a5a7f64adc93954a38c421c1aa50c3370e3d4d260b49348a93f0fd4a3a549d82d249d2a4dc66d29330d1438f54978642082418354958d161932a49c8610fd9524615486c4a91f086c18c548d919a522e3b08706a91319643835487867a49e2a42c215223d520e250925ca9030fd429a547f8752116aa3ec371071551ee37286810e8151d633780ad08514976a0d925d0a522334a3a5479900220b2a3bd24f0a5251d63148726a8e74e942e154718be20e542f3546f90aa14aaa36c5f109f61bb2a35d2c30e1151a634285e6a8cf20ec46254658a2e48a2a31c36d07554fb69f688c4a8c31c24a2fd3670609517632d84fd093e516e1c084c3081a516640d8838a88b1b54a1684ff24a60e5442894450bcd515e25384ff2881515634086e5079e514e1ee85e6a8a31a0437285ef0bce513e0fb861aa89b4be4294544b872a116aa24c6650d8e1c5aa23c8a70dda20fe41f88a8a88b21842f886eca887199c1c485ce8f9721543e554118cca5042a20c381274550fe3b088aaa87b053c28f543b829e1482a1cc5f50ddd50de10a8318a86b13f49b4d41b26d150ce378886110a150c619a8318a85f09ec13e821903c150b625384ff24a650ae270884110a150a610d8312a84f508429654258bea4c5e32d9316a7474e8c9395423919a4be49395421a56e1c22a0fc6610e1150761c09212a8374be43b088b6a833) (q (ReplayFast.packedGroup 6 0x2b32b64c0c31de5526633686af29315b1e2fb8e24ad8b018c02f8520ad8704c4075811ead830f6429056ab90e6214a7d8c5b71f625aac1c08dc92d6b17cc6e24fb18bfe17d46e183811c5d3eb67d68fb1077e3f129d6d6b5275a3d32783c13b026e3c1ab5fc039006a0962b5ec0c92d7701fc04f56b98b6a16ecac955c781a603147794e638b6a16dc73195c71cad5ade15d8c74aacf0bc4ab382f4ad6b07b40f48f3a9f5b0f1c1e18facad67557c984539782724e5a76ec0c901a23b72b50d6a11c210b361669688ad2b0f3cb4a4f038f32048277ecf0309ae3bf2b58c06f00da0bdab57c07500ee0bdab56cfc10d223da272ec5b50b6e394c72f85ff1cb95aae2da85b71c6e5aa671485f31c6136666cd8d990bea365a9cfc121273e143aa3cc4d128f15a9e064807f013e057e0af8190ad1316d42dd96889d335a9c74885ff1d315a9e2fa85f71d255a9694487d89e57170479556a382660482b50c5b50b6e38342fa8e0aad3f1ad435f85b70b7213d4279844707595a7639d8752ad373cccb4ccfc10b063f2aa00c65b07025002b4bc5b50b720e3ab4ac5b70b72139c1d7569387a60e32b48c3d3071d5a3e1e980e1083a126a71ac5b50b6e38b471d85f31c693dce4668305a4d20c1279fcf3f0b823dcab46c14f00f207fc0fd8254ad171f043af568983f6072ab43c3db2d0b039c24c5683868a5a06363871eacff059c0b18028acfb19dc36892d0a2431b2c8904105812e04140b552b1a562143aa3cc3c50afa10c41cc947908fd59ee16c966d2cf319a42e7567786da0e3ab3ac3cf0a3959ce1fd8460ace31eac3c58110acdf07d40f052b3827a4acab36c19f038d55f6253957cacd70abc10f8312acd3175c0fe85ceaccf199c1c385d6accb19bc12c566387ea14e2457c64b043e08844575661869e21acb2fd4d9119d58461c09610a4bb12842a8925cacbb1b74968565b8a0e4da2a72c8a90de14fa6a7293e8acb351ac3935657836a531a453c5af114d04fe09f8128acab1b0c299924b0635594e95b852eaca31c1c95b93aaac9f4a0c9f8564d8e1a4b74975564b8e0e5926a1f86ecac8f0a5c37187b2ac8b15a43a45643ac3e1a4aa23c6790b5e17dca235641918621cc349563f89f613cab1ec4af09dd58ee1d486e909dd4ee636d93b8ac7319a412b563787c610eab1ac5ff0dd94aa62db92a8ac674dac46a92d0ac63156c0ae55eb8cba06d4af5562f869e4b42b16c5f30cea4baab15c55b290158a6af286ecac4f1bb441f85e0ac4b4b443158302ac471f74430938d057e12f437856218dde587e4308890ac3b0a1c118561b8dd2179a975c65725d50c06317830111395866aaf92d0ac2f1594a3d56158532227445586eea98f563414b94c6ac274e9442956118b861034b07c81d10ed58362af8740ac1707f40e7560987ae0e4ab03c2970f65581633b834d2b31580e1bc840cac030d2c9d893a9a7520d7aaffc81d112d57f6143835eabf7082418155f98be20a0434a55f784060bd2afac4872695574e14095d2abe71ae416855d9abb22342af8c1c50cd2094a436c86d111d57beac188ceabdb17fcaf5c5c52bd3579437755e78bfe170aaf2c86d115551cea3988b0aa374e94a8d55e381ca065aaf0d24f25a1577e156811705a5576e2f985c2abb321cc34a54b7842a52daaeac3270e11574e0d58252a9ef05a4a71c4af24e9448633494e28f0f1c0ca7b442d875e0eac89095468207040c08086c480170fc434595cc8007002c0018433016a0e6440a8786884b10b431d84248f6303443d8847eab970abc10f8318ab8b0edc1b481132b960e0aae0c6690ba156f606894658f5a0642953c38f0716199c953543d8f26047a9c0c02d019a1d7a91fc63d0c9610a23cec6cb0bad118e40a879c88bb1174231518f8d021d228c2c76b0fae0a328aec583247904ae09592428f6b07a4021803103324e040ea87c10f6a1d7c30081b882575714a02947b0af604ac8c2918f22ba44a494f857d225a43ce8798618a2bb501409595c5231e3ce48c282870dfe15ec3448517225a45742bd849909360fc4ae695cea31f5014ae2812b230a16042bf918f050e1bfc2bd915d0932126c34392bf07e21adc35a95cd1542150429a8aa2a31f15ecae0943d245145762bd806f00da147c8ae518582565714a02857b230a463c2c09464a31f44a494f857d07ba44b28c2c07700ea57141ec915d85ea56f488850a380ee558a095d40528f604ac2a38471214601d403b8b4705ea2d0c2fb91c907b6476a851c12b085e5014a3d857b0762428c24c80e701b6461421c9046a14704ac238918b243210e4aea905e8257428c23c95c5280a574c03a807705ea04acaec83d907b60f348ae918f0afe43fa8aec6890e8e51ec130915d0afe44428aed23f2192486c8ae95daabb344a42bf95d92451574e8518479080a5714a02857b2ba6575c89494658afe5192aebc0e70935574e2bd90ff231615fc24d928d231d428eae294050dfe15ecae990a30b0215fc34487410e8e1ad4aef95e10a3e053c8ca806d04ba575c8e455e1a31e48a406f825d2bad577e34487410d6a1d1ca3d86ff2bb2463c914826104ba56bc1ed83cd161a57768ae923eabb301d4095868907b20f3c8c59219218e575426f84631631428e2bd90ff2bb244a42be90a32259448e03b90f380e61462851d47b0d12) (ReplayFast.packedGroup 6 0x5f6c1a6834b19bd5f6e6a7834f19615f6610d911eafaf03dc09457d5ac3e5e72be9c56328095ee62af97b8afa31b74927928925a218ac9b157cfa78e22ec944924f0cb2518418386a10c564b42be6c6d10dba337297bc6590b890ab636182ad25ee14f2be5c6d10ff21fdc3b0924f2af61c22be4c36105ca0b9c3719388af7312dc10982ab037a06a413081db2b6a5ee429a86b12acd12de25a967f0a6e14e425b8401005112d625a83ff0a695f1e1fa80ad0cde10aabe2c03900d200dc03382f5059d5f0eab382d0af83086c15481df2f7f06f40d457bd8d7e1932bddc2a9286d4a562479294af735ee43618534af7314e429a86b1096a0b440de967eaf6f1b44bd957b5842a094abd9c5ff2f6357bcb3e57afad5e5eb6101861aabb319dc328967d0bfe5762bd5c31f036a57ecb5293b6af470c7c32897a30ece57eabd4c67706560a1cad957a78cda2faabd2c34b23315e8e0da975b841258722f1c2110cea17cc2f185c50d2a07440d582812eb609dabd0c3230e1222ec944834d0dba4d8c315946aaccf22ec3159666af3f0f441d55589890e5622bcec5ff2f0558ae257962aab2719bcb32959304ad509e1f29426af3714fc3a057998abe229638e863b11495e5eb108694af2b19742ff97832bca54529adc66d042a4d6abc9d55f2cf951aea3592d0abf70a6419295faad8f17fcb6357838dae1bba078c4ad01e156462db9590a9e31c0ca7853e18e064f82930c5b724c119263249782a91b194ca46577f8ca65dfab30c6d12cc15b5e09b96d6a88f1b7ca2355a387a2568aa16c6d5285958ce36e9632842f0cfc10b57498ca65d22394c3210e5155b6077956ca71303bc9c457918da25962318c1330321000e0638002860318c418050f387ba43caacbc6252b2d50d62a09434a74712849d148bf8c7222fabc2c29f2f09597633b965cae6f0d14b9b56ef87865bbab72c1352dc9567e060959ea96f0cd4a5b54398da650e23b9c5b10ee506762d9819c86d716c41b556838cce5a0abb9c0df2ee55e3e1ed930aaf1b0d0cad85735866e5cd2b7bc14d2ded5b9e37396e6abcf1944af348a78cfa229aa97c33b2a5d55760fc955caadf031cab7556b81a655aabc5c55d27e9224e098889291171b64445487183fe21c2bc4c03f20c559de1e59676af0f0f54b4b518f8dca463aa55c6cb2955518e1e59462a7b70f349ed52af87964aba956c039255958ce1a8963325795e16104835106055e0ead6809702d55236a46965caeaf0ab4bab5781a5ea4dbc0b08318aeff51acb2e539bab9a106c12a537382724e6a923c0ad0b6a0fd4923842b0c9a058c0b3838726e55df61a2871caccf4a2418142178d96071443d9667042e084c01482ad022e0b5abbdc3452d0153061a094c0aef3154429647f38fe60c2224bc4970e5d565630e86232b295dde1ee8520a6f307fc9bc57758d0a17aabb9c1f904860a4abb8c89d0fca0b9abb7c3c501a61d7abb6c3d90a395dae335871eaed31a2cacd57678d165032bb2c6e90bd95d8e02081350ed9001e1cc800701695d8606d844d28195d7e345845eaebb190c3258464a8a35144309575b8c6e190c129529184024a42bacc097012a1932babc2ab00515d5632f83e5081952463819490aea70cb49e3943f287158061909600aea30aac1569310ae9f50dc955974d82ca0584974574b87c61032ba4c2870e1a5d1e96e8696ae8b0f341d6574396962ca42a68b5884fb1bfc34487410d6a193213ac27d0c8609d2ba0c5af0cea4bfab9fc21b062d5cf658e973b8ac6159458c57398d621c7ab40c6652d015cdea93866d0d661c7ab9ad11f0d925cce31e871eae6314e429d84af0aed5cbe0df81a8ae5b230c9d285c6abb71944aed572b81ae5032b94c4af0ad214d2b93c6df09fe511aad5c1312b5505060a08126ae4b4d144238510ae471e0cb6a56f187565bc41d755ad820e56b2b90c07d018202820e9c19903a55c7e01983bf268955b604180c3026655b4ad085432711004600b801102920f6403c571d879e01e20afc15f01415c6e2cb8196ae334d143d78190ae2f13ac28b425b8b1e145a128c2510c7a096a091c1232e2b118c1ce5671ace20642b89c3d7071d5c461e883aeae1f071cb3c81caae1b0f5428e570b829e5c261ee851cae0f01f4059570586da0f2c1c5570380fe0282b7cc1372df15c06373856d2dd14e26099938902415bfe03e80c101695bf60a782f4adf70f3c1d556f981d65b5a492c929124a01e23a3c6870e8d5bde1ec859b0a3d56ee02295baadeb004400b8078801f003c00a8078ade701b40388520ade31a0c2f4408d811a023c326566d89d65bb22e5c3d70b9507c60f8966c8edf00bc3b756ef86d2177c1cd56ed828654b2b75c3d90b32126ab74c6870e915b9e2b695008e530d341048728a7e715b49f955b38dba0d3c92892d088af0d04ad9437186e20e42135c45108ae193212fc25f04d61932b72c4d702415b8e0a184eb0251075e3e381d6adc3009c011838f00ea046ab6fc07100de0e3c01381caa737044c9cd850eadbb03fc3bb528d80e24a32b6dc20303f61742b6cc455281903c607780f10f9614bab6bc191224a044a948c0e725215b5604180b2ada71b2436381caa01740241ac900aad9f024497456cdad9a5b3ab68cd03069635d2b67caff06962b9ab66c34d069e2b3ab65cab5069a)))) (q (q (ReplayFast.packedGroup 6 0x609e06f80aea30305cc12c422d837a09620eec1dd230208b2c11c36f080546068c08353290a608ac12c0ad031152161999484a3031d2cb69918106a6086ca7c934f235546061a99180a66319e4998582385e246aac10c06f00da0bd2c0fc5f70d2960661a9973eb02314dc29c86c30c960c62b69cb79050e2abaaf6c5ff1d7954e635b853c8843106c210864ca17b0d4ca9c500f870242f4540c4a1201d08b61168b8115022deaabcd3a510364f92540c45715014b8632895eca01f0f942974a81a93219b419d821504460bc4b40871f2e6e1aac35886b3063205a40b081651502046c0b6817300ea01cc0a4825904ae186c16c96d304d2099c2f480272dc24aac8079589084a0eb42c984ef25c1403e201842f209e403c88580c900fa027cad296fe9503085419d866d0e3e1acc18c816102d21ac43558a812b1202b40c4859d0b2e064c09384f325c12a0610a833b0cda1c7c359831902d2054cb9b9681293255e4134826125562a041719821236d55e619d82150cda1c7c359831923424f2c8b5835d221555ce8cc916506ba440a8c1c6d72ae65e728bec86d0d2945663d9886ea17b584c2e3422d845a2e026e0c141024e04641694ca986de19323e5c6370c82108a171c36f072108b60ee9811303208b45bd42dd83fe0bd2116c22d067a185465497350d9209a4130976b304a05a40a98161024e2a042d68dc11d1a55e46e68d1909420e041f290bd22b214bc17182dd0f9537068be8ec116292a0675a8e7f1b82342c25083e50dae14bc42888612f061bc42f88a8109fe17a43748e5a99530a048c181691951606e1ea838eafab3dac0d594c6995318549a68161024e468485891ab0656098464f8ca9192630ec8aa84a10dae5e7416e97d4b0336044116833d04361854b9f831904d2099c35986b90d860aa4158871f269a046c093863b1142060c2ce85970b3e13cc23092e1ae8647428c1cc17183e30845d686510bfe5e7445893a510e6579c34a8379070219e45e98be10cd657d2760c6510bfe12841c083e5303e170a116d81b02a60cf40b498191d821b24bb5871f0c9e6094c118eb11d16372c250838107ca47948c1852f045a4b82c11c28716da608c6e683812305609615483910726009c03a807703920bd4168582396da0a1c2ff91932c12460cc10c381162945f66d783812bce4e94458979d19f544ee1af876511693b060a998192276329c7588e8b065606d42d686f90942345476094c6a277054cc0c982102a660645b6913b0bfe2dfa89dc28722fa582c89d81b51599606660b8c1f1842303425098190d925dac5e9838107ca579cc0fd6130a5d6066c0c8b96b0370cf4c0d981f156260861958accb033305c2d698191841607e19e95cb039a2ac4c0f8ca71d6206d4178913cb03f0a1c8bc581d87ae186ac0ccbad30321b5c14b97eeb0370aa43649733ae660c62c0ccc17183e3084bce8bacb0236044b40874cac07580c2e75817850e2ac2c04d7e32ff20e2abfbc36f07155f96333852f07c219325d5c6d509fe1bc24c0c5f1035617420eecbab03ba1d2cbfb41dd97560d240ee821506261acc5c0895b8cda1c7a0eecbab2fca5fdc1a4973504360bc418b8b7b16fe0e9c0b481dc874f184c54091d283bb0d24b9a8b7f12b650a4359976b04360c5c15886c30d720a54b358685130205941d381dd0bce513e2f78513289d26065bf82f106922d2cc04859d130209ec06a8189302b052408d4a818bfe603a4adc95b15010e9e02683a700515f568e688a8a8a701dc28e54338a3a59d4a294babafca0cf4c08833906920cd410d8b7d155e2de45b585ad0bfe2eac29f85650ac6157ca199577063657ac37782952fde32425d5caaf050e2df41a4918f2a022dcc36786e72c5a5f545d558138be63afac08c33d0e99603632885f32c5a21b4a8a576784ee5d9c13a49818c2a603428e495b9302256abded7bd0a6947367c08f7d0f6546ee8e690af09be46eac07c5f71d5d260653789812f2a26b2c06c07126b9602e8e59083098246da0eec6850bde179c27a81dd0c3601d409358099c361b5427f86f11ef63ddcab957e5b0025f92c03d19f06b24422c02c4a10a5d600e07382928c2318440fc85d0a6674ccc3258538b0030cf4b4057ff84ee4d5413f47778eee13e29bec04b26f95ff630c85d0aff759a430c85ceaff35f8c03b83d7038e1742bf2d7e52fef1d34991874d069214fc2b285630abe086c5be9433062d5f9619c97e4afeb195c11957f3884a10a401d92f4afcb1d341a48b7d155e2de414397e50abe463ca808b730d9e1b9c33a85f717565fc6975961f2f055f961a4874d16fa086cbf2853f0b1e15942b19577066a0bc4a19831b052a2d245ab84ff0de23ddcbf7d7ed115550ceabb8153164e2d245ab83e909fe129ca1957e596f22abc1a4918f2a021b3c5b986750bee5f943775433a86614c2bf6c6f909422272980c2150cd2463c34495010d565fb413b80052602497e2e8925f0bad5fb633482410ba2175c68bc3d726152eae33a8d17175633b42fb865709fe1a54bf5d61f0dd95fa617a82d4afcf036414957e5ac3e4baabf1c5d72cd2071abf0c6d10db63842a26c34f2cb94ee69dc84a70a9e513446657df8bfe19449d287d310e6579c119840b0d35546e2ff86512bb259f414088d12a36094abeec3d10c3557ce35595f2afb7) (ReplayFast.packedGroup 6 0x62ee0a986d70ca61c1c45d84a12f760bc4a1b8295239962e63298707118e1d9445d931d0a5e14ac1f0853f195262c4344853f0dfe0d4c10d9501231e1ad437392cd1ca562de23f98b58ab2200c4144ca98d121bfc65495cd0b6e16d46bb4ca98d124b5c5e5c6b52a011ec62da9835295619a43448211195112360ee848d17961ec438282f1316a555c1a391a0b16b194c38388c110c22eac0a998b5264e158c58258b58ca61c1c0a988bb263a49ccc52c53f264d1ec6329870711764c74250857b150214bc31483e90f626292c59c349314562964638765118221845cd8cbf1756628c66183492e012f2e246857b179662ccc528aceb167194c38388c70eca22ec98e88c110c21284bc18bab0bee6294c589273278214a431487b0b1631a2429f8a99314662be1a4918f0e921b9c6ab58a582a60aa485e58a3865e57f25e5c6530e0e22ec98e84a1150214bc295862907d214fc3d88cad066a4c8a3d8c8c70eca230443086d72f062eac37885f10c1217dc2858bcb065e0a1cba487b106cd2f2e5df8bc32a322f2a246c48d3146629456786530e0e2304c54c2f131522ad2c56c563231d62ae1a4918eb1531b5c37a832d314f0a5cc4258a582a60d4c92d58a38ca61c1c45d931d1182128437a8a810a5e14ac316853f314230f4a898cacb1430ce4991448d8ca61c1c45d931d1182218446193a50dfe0cfc3448211308a12340a997bb313e5e7457a589f995a61e465c448d89422a04295853f26463494bce8cac84cb0fd4380866f015a5f1ca3a8593091a520425b84b5071e1b0c10981bf248e095413281a8b13b0fec2ae8538b13711acba558998dc64e329fed3fd0b8d45f632a917d262d128e085809b02fd077625181dd16fd625e37d829f27621b8c9475895870216b41f28655274a206c43f93170d1a1032c49d677084962469d894932f05623e1a594cab11b583ca9b588b90061562c44c31f069661641af41dd894607745bd58878cc60c7c0da8381276e21d42e358859efa588ac41c209063e08c49e293b6afd75fac97558818d160fec2ae84b704325ef2c3fc6510b5a1bec9d2887f2bce082c106837f06f64a729d4c679275161f63198308b0f71a2c1fd864cb0f30e04af35877863e4edac3ac38f084961ce0a98538b0e319acbc6501fa44e102c80f586f86f2042c26352878daa4a1ac36c34906bd61ae41a84c2b0d301d4c33c0730c3561963158694b0c3195c0da98518bfe4b842e286a127655f7632885ff0d254ea62358692999f19e42ff8651070211acaf3886d90da1a4a60bc211263d077625181dd15cd1fce3f98a80874f0c849d495fa83bb0e9c2518ccf03ba0c74c289601172e6184c2e81530fda4d8c18084a1093e3034b188bfe83bb333c17883a709461d340ee8c170d8e5f74b009867172d5f765de8c4f2f2a35f2667c3a709461d340ee86c90686305a42bc8570fda14bc316938c9877185416e4c17aed630ecb00968117a660ec60b4c3baed634bcc1d96811af90e9e251874d03ba6144c3283a718760c7c1a2821105e2526433686fd2ef6342c2ff91a50c261a143268ccf2b1221ec1fb82d906aa5ffa667cd0b199e58241c0919a874f128c3a6834530a2619417884a30e9a08441a5866d2ef661a40d5887b04a60e9c8cc831f193e60ec62f43a7851e5dec13082692fba0e9ac34c6d725c2327cc33c31f2341619625184570e99617e42b8a80afbb19b4bbd871f0d5617a4bee85eeb0a307742518afeaf4b0c7cbd2584d8cea17dcbf857bf8fda0c049b14d17a956448468b939a838702b4c2681c2ada716bc36997ecad7b0aacbdf52f38d021b942f444a589fe1312251c74b03ba6144b69874b16fa088c3a58afd16f224744908acb05320c7c572834b30b261841b0815330ba1fb440c83030c4618cc105820d0602128424f84a509462d5c5a4875d307249b43bc8b13164e5af4979585d86960c7cc2c835f05160a64c2f430186960c7cc2c835f0516618436b82990df618bc18086a9298e1f9445587e130b9618e08782beb0c30c7c14c834b30b2532c1af87ed0516617e3ee87e710c24edcc2ec2bf021e1ed242bc6fb10a2215c9c6936b30b718bc18558598dae0c7c14c86fb0ff61fe4b1192690c5e4d8a3dac6d72f061ed49d7585787aa0e2ac28c1dd30a21d2cb69cafd2da62b92c28c74b30a22df2bdcc217308957ce19f86890abe5ee425b8749055606f435595f2b0ab180c1e3847b02725c92c28c2110d121d2c37f833f16f2247c4918ae50dae614443d821703564b845b558538abe12dac28cb13308a60ec5b5584f867e19bc056887b2d7e06140c381c5037a167c08b9475084a0fcc97a8063071d613619f819302326092af9d5672be5612e1f4852e838719bc32195d12cca5afc0e19294b0931594b7457bf84265efac23c55f26c94e6e10898450cde08442da94ab038a4e6ac22c5b50cd252ac6549834ac030a1cb0056d3ada6580455758438432077c0d458418c9256b4326821d02d560fe01c803504a160f62af868904224e4419f84b72f7206f413d93772b360942c1dc3812f3a5794af351838b5a1bec14f9182880f101c34b58398abe598ac1bc48d071d60d6a55912107ae0e2ac19c48707e210a2c18d269292d60be012816ab05b2bf41908aaea9fb1b2ca7e582b882608ac1af55138dae544ac14cf6b298d)) (q (ReplayFast.packedGroup 6 0x1bd41a99485231e328ca6f82952a4d26ee329870711764c74c5089878a7e159493993c11b1d24de9948a808f6b35849d298788aaf157c1a99334841f1b9cb1e40838106077410785570f6a24dc2af962b130e23044308bab12662ec46ab98ab1369261e3868a98926f2ecc38689b511820d244308bab12663544c568d628f6b155c3da89870abe520435f89bb126e587c5d549378ca60fd437f893719761a04ae649bbac5626f44dd8264930f32d43dac7b50dae44945d589332f3a5e0c2f88d3b11821f9c4c38d6331562e724c3d62b1aae261c8c74b9d9ac61a049554b438d121d224c3d4810d7e0fd437f87392b9924de33a85f70d26119ca3a45578aae24dc2b1855f1686157c2b1873b290a35dcadb8c2c926f2e745db88c110c22eac49989371795155e2ab873b0ac6157c4c38b43954635dc38649b58e1a4c64c514987a90a2cf455f8bab287e56da2abc653130e155c1a4918f195226d4460886117562d0c5e5cbcb1c85155e36b8653136a230446387dd0fce21843b286f13146142c991831d06be0a2c2ab8b9d066a2e32654c653126622ac3b089b4973b05a4b314987973a0d248c78987176e23044308bab2f3a32a45a1d62b168532a68c78e7726024c8a5cec2150cde088c36b86ff176e230446387dd0fce21843b28bab0de2142c5ce835f0516155c65483f50d125ef2654d3232a020ccc3738c7e976f194c4dacb9d0e11261e32986750bee24cc458887329ae1a52107c08303ba083c56786531fa2194c4da87071182231c4308765175624cc4c38349231e2f2c6734987b146261a4dac6530e0e23044308933136a24dc66549b58ca61c1c46193a530f223044308933126e26d25d3c6690ba526d66828ba72645083e0418ca9041e1ed62af8af0841f1b5c0ee8653041e1c1c46088c70fce21843b28bab12665e0c37885f109f61ed41a4918f1aae217634494b08f6b628c5d98bb1176e1b9c25786810bd213cc0e8811d05d5083e36b81dd0ca644945d589332f3a5e0c2f8870711821f9c1078d1f1a4e34943738681231e17a4890834903a24ebc61e420f92662eac34498af03ba194c38388c10fce1b5cbc18bab2f3a24cc37888c70eca230c40d850b0c1618242bd820f10b9155e14b87b50579083e0ee86530e0e23043f385f10d12231c3b28837118621cc40d857b065a083c37285e903a20b9c17586a700824a742ab836517425c622abc57b05161a441ae82a30aae26d2955cd511ac6358437385e9224207449d78c44a24b194ca4588aa9953020c0ee865319523f462b1855f0e0e35de460886117562cf269dc6530e0d32a604186d703ba194cc5087071182231c4308765175624ccbc186f10c12182c2858d3b1952628c5e28d33178534ee3298707118e1d9446087e71186206c69d8349231e1a2499a87490dce390a69dc6530af64c8c18e885d86c20d7c145869110ba0a84bb1946485430ba417582a100865a2c0ea4d3382d258c2654c349231e2c325e5c6e72a012e9e1a99300974311ec06486970c5210425cec31d264526d6915859f225d2176019802d08290a8e42e885b05464d1205ac0b5091b4e2c0c842a3aec6010c175415f80fe03240af4083891a020c15181dd0ca61c1c463876511764c744608861175624ccc5d8cbb231e62cc5cc448d81060a8c2464987974e24de37295008f07199c2e7448d83ba194c38388c70eca22ec98e88c110c212845d589331fa214bc29583e90a7e1a2424698a30692463c3a486e719cd12365d096e71739020e151848d1796020a293d54b023d083e6bb91211891020e0ee84a10ca61c1c45d88c310e62304430857b195224cc41b929d080a4c745d580830dde1bcc34e85090a16083c9e085290c524b7c3498289051611fc41689870ed9083e11181dd0942194c38388c1106e4a744638765118621cc45d86f50a4e32ec2db87830cf24b7c34992ff051202144c3976f0f3e083c00481588f0714fc32986ff0f0634ec34d47838f0615ec144828b31161d7a3c1c00b1369020e3298707118221845d588bb12664c7404193c1126e15942b18d32810717c432987071182218425088c310e624cc41b88c70eca209c2bd853f0a4e24dc65d86790d021b948c785e706920e54041869706be0d942338473065a062c3c184c509f6168a3c1c0ed026e59c23c0d1250321020e33c860b0c124a741458691087a00fcb6a80830f061e043b687a10a1613140768158a53b00bc01984c6926f24dc1f88cae9a7710142bd98b701a20d941a4918f2b1234ea654c6530e0e22ec98e84a10a5e14ac1f0862907da0fa42028ca90a7e194c38388c110c2230c4398bab126e4b7c34986f305161424c5b4bcb854607745e586530e0e22ec98e88c110c22eac7e8d3290a7e15942b193c119a12f2e246866f03ba194c38388bb263a1284297852b07c214fc3448bcb255532a6329870711822184461887310fa17dc36985e125be1a4c376828b28f124de2ff8ca8926717dc36986ee854712340ee86530e0e230443084a10dae5e74bc18bab0de2182430585f70a1662e4c54973d2652194c38388c70eca22ec98e86f5316214a48e88fd107da0fbc61d87b323220a841518287051624dc499929cae7b194c38388bb263a15ec29f856527825cf2c5dc53f0aca158c9e08d32b15362ec0a986530e0e2304108984f3151) (q (ReplayFast.packedGroup 6 0x141c37888ab25f220d454084c30702358298ccd5f1ae23b046b653018eaa4bb61a99736a55739b4677983b1cdd449614b91cc894b127c2524fd1833e0952723c3f5085137766ee88c09c8705a4a7d4ddd90c22eaa6d2c70d0e222f4a4cec34b133935de2d7951085130a24261479d838a1e74c3794fc9aaf0c8c1a58bb683bb14240ee42eb819e1b5c5d586ef0de24e241e481ef0a160bac0c88043268d349e36b978306c20d7c37883c9019e07bc0eec50b2e31020e0ee870501061d3268fc429306e10aa387c3230dea0d2c14f86e30e1d0ab61568d178c8a1b125a1c29f1685261e33780ad130d11de1be8476855b0aac1564d09aeae1b1223bc4770819332e2c99474998718bc3528302986f0fec29c4b43893e330a515c4670b451dd63ab8774930f0a0412a485da3e2165c8894759855250c2144c5f106f2173a132c7591051020e0ee808304ca0a241a58ae085130a245bb47c5a6ce1c32144c2890f891f561f1887e8f8b0c8c385899d15c1178e14687d50f310a2619184a1176e2b82132c1dd01060994144834b15c50a2619186530e1222ec944931d11820a2429f85630abe2b8c19186f5053e4d8c317863324a6391c24f989885130c8c329870911764a2414485e315c60c8cc4787c502a6127cc23885d1c8d178e8c783230ca61c24461887310fa4e9437f84a10f8a1a243a486cf11960a6461b89871a1e345c19f85e31a111f1614f88cb0d9e2d0a144cae305121ce439a83230ca61c2445d9289311e4d8c0a9862b16aa0a7c3298709118621cc46086f50a7214dcb1883fb093a232ca6f86e30f8a377472f8a2d145611acc29869303be536a661c6e311951f16c1c96311b490a2639c83230ca61c2446188bb2512231c3b288c10fce1f7441b881b274a1bd42bd84a115c60a7c9d8988f26c6537c4658aad02a6081410586e30f8a0a2456447c5922e246448d84a1253a1bfc2bd984f2f722c446618b68851356e415f813706be0a2414597c9032207543e287ae99870e0498b9755098e61542614c338dda12ecaf34c3183560a041028252933b0c8c5d4485b809601342f747b78c960952132c57b0106077419186530e1223043f3886111764a244638765131a4c7413287b710b626742bd83230ca61c2446087e710c222ec94488c70eca26344618873231e2a5c56f8287185719d4c0f498d8dae0a7c1a5988f17560d841af82e905164e223dbc26503ba020c19186530e12230443087b70696263442dc85b0abe2b6242dd18f0d12216c3a4498d86960c8c329870911764c744c6899d8a7e15949e08ad2931b463c5a1834b0646194c38488c110c2216e3738adf10b62b5a3dbc26503ba020c19186530e12230443087b7175226342b1855f175633824c6c689231e0c8c329870911862ea44608861274a1bfc3a486b70dce08444ce8c2b290226346659727198530ae679885b19c1267619186530e12230443088c311764a245d4918f0e921b9c9d2840530f22b64c23899d02a654ec61547b784ca077404183230ca61c24463876511764a2498e88c110c21f7446193a509422edc3db4c2b985630cc42dc5f7250d1ede37f86890422216c9e0853f0a9a1d243738ad684cb07740418265069230c419186530e122ea43db4c3186920c8c2508bb70f6f26d454b42658e721cec1a481dd01060c8c329870911864e943db8ba91a3e0994c3c840504460d24463876511764a2446087dd1186206c37f857b0422267461883e107f62b4c559846b053254ec2088361057e04dcb534c31af7a14e433481532a7630c24cec2110dfe355cc22828f133a266caf9426595a2239c4758264931b349c4c6958907f6332433497bc9aaf0cfcc1f983c931b263c4c68265197d349e2ff95e7250e0de4be38cbf24de330a68fc3230ca61c241a48ad9175322ec94488c110c21f9c36b829f311e4d8c5d586f105d2083428595a08f6f1ce437f81dd06460d242508bb70ca61c244608837253a22ec98e92890446231c3b288610fba230c9d2857b042223a442d867907d22ea40a981551a3e2acc14c93b706c20d7c18182bf05120a2c1058137032261fc3db87aa9a3f23ac47397b9309e2b746678ad090b723ac47382230af62b4cac48ad130f249cc56e97b915660a649db8bab06be0c0c2ac82890416216c3dc81b8976f1b5cab8408381062ddc0418bb715f1339e1968cbb926e328e460870a97971e543d08158976f020c0ee8bb719461c2c4608bcb19531b9c2b1950099470cbc5554bcb90c22eac5a24bb7810607741a98ae1290a0bc4a428339179623045db4bcb8dea2b1c1968f6b126d2ede563832d0e152ea6250984a926f1b5c49b4b9d8cbe26f61f28410926f0a5cb11408383ba020c49b8afa937705a4bdd482b905611fa49bc55716aa194c2508707118622ec439931d137626f449b8b9d176e4c748c786ff1752343cb168689043654049938d090d6a054cbf24b9d8692261e4da8ba8926f194c38388bb263a261c49b8ccc937b194c38388bb263a26f45ce8bb78a7e15949e08b24973b194c38388c109421bd48c78b9d052e537c5b84b9d843653e456449bd869226d455649bb95c60854329870711764c7425086ff137619bc4de853f0e761cdc294948507c20bc47bf864c937b26ec10a86530e0e23043ee89bd065a56340d592ec937b194c38388c10942) (ReplayFast.packedGroup 6 0x5ddc1ee98669ac719ac6b18cad1abd358e335978d195a34266238d6d196e5e7414b85ad0dae5fba656c33d0e3e1acc5d14c3d835e22a25d1c353285106be36b960682ff020c0bf81af161d1ed628384a106960a7c3c393830c5e18b43f68851061609b6440815502ae09b23c3c6fb053e1ed20d7c1af0f0e2c1a3d8c6810bcd1e1e3c38ba30942088c5688a41156d1e1e3c387b11745309e32b975a97472b44b008a9a94c719b4a4c95088f0f1284585918315a105fe04181af02fe2d743c38b5294870f541c9488991125d2a3c3c7550f0e1b1c3328a4315c11e1e3c38ae09487141c1a5829f0dae162c9c1815502ae2144a03826d89420d2c14f86d7286222ac45488352fda1f8c94e84c50b6216cc17382e9008609b23c3c50709420d2c14f86d72862162c45588a902aa055c97c88352fda1f8ca03929d098a16b42d885b305d2298c136c75b02624e120bfc083035e05fc521826d0f0e21a6b008ad88f0f06bc551826d894611e4283875510d214fc2a085430f0e58045d08add0d8e199411085b50d121bfc56b8ad311d62b7c3739701075217bc0ef827304da4a2cac883f907fa12cc68498088f0f12842518aa70eaa2a5c520878706862a525d0c6750bee1b4cbf54a4382fe020c18081ae8baf1b1c33285d686032b6cb008aa482ff020c0bf83008947141cc3c85ff187a4e9434f88b10dd905fe0bf8755068a1e1c5a7983b15b105fe2838755068a05fca1884a1187a1e1c56e430181062d3404181af0446128c3d88adb09420c02520c31f30ba5efa180c301158261743f6458b8942617a251cadb30762d6a180cadb15820d2c14f831f06020c0a0d7c4a3035e2ba425181af0b162be22e7c4690a8621a22c5c5cf094606bc3aa858b17660a1c65a84790caa141c36b983b0de2358445888b3116a2184363866510e61d8c3b294b10d2e16141af86750a7e0d248c78d628b17173c25181af0b1521a642692728b17141c1f284a108f219543aa943b159e1b1c33286d70f0e162c1a188a905e2449455a45cf894606bc5794221807600e42eb41af8eaa06bc4348a41161e2c1c19e86650d8e2b4425085070dae1bc49c188ab10a220d426183790b9e17c452195cb04425f8a521c1530a5e2a6c31497f094832c3c19e8a41178a33146d486d70bfe57ac2648c5494831284283833d14822e6c66486570bfe1bcc45888ab274a20d42e29515098a06ac613810b2a3929062508507067a1b5c37888ab115220d4262810b1482290c54d8b0b156e29261959860948749fc0d592e11615290636482f1239a0a5c55b4869867a36cc5e38cc710d25a046d848698bfe4ed462b84c986a65f620d7c755067a06bcb4084c88f0f11e43aa86650d8e141c9c194b1294e6084b6d82f500ea053c434458ba7061bcc40c948a8993141c19e858b0f0e33d46038e790dae198c1c086f1116222ac9d2883529fe13240d581b502165474646478788f21e1c32a8ba319e20a1cc3c85ff10be224434d478788f2141c36b86f111661d8c3c385848b17141c2c58a4111561bc436b8ae09483128441a84c307022d9a2c5c507094230f4a88817f88f219541f284a1116222ac459881b25f220d43b18411150213142c5809b02a6042c0c5817e835f1d5419e9681035d1e1e29f9322835f3b049558755067a1be42508cad09fe06bc67f8e4d0dae1e1c17895353052325a3c3c6e71492292c19e86c906a61e1a0d7c4ff09421be472582f1035e2e9467e9861185d06be7b586550dae60ec5218a41181e3254143893730521fec40c8891035e0d9c5d081dc995b12846568cff26023a4a760cec130021d52110c2a90632088426284c302160de4a599669304252e4057817e9d831d5419e91e909fe3b046088e6f14963a4c5248e4d0cc60cac1c086e7192e1b2415494f102a62a048078853045e206ca9b4ec19d82392ca6f4ec19d8260ec607832b19293b065d2832b185d392e36482a92f8a3b045228e4b0dce0d4c9f04ec1b0763b044cc8ce302a61b9ca7851e9a3d239bc67f8e9309424c0636b83812b0a1bc28f4d4df195b12845ad8c3d87024ffcc3c4869893647a2251c75528824c045798507068a19b42518d291a4232b437c84a10dae1bc44558835098a130c1bc88691a4a1b1c3d885d705e25f5461e4869821616b497097ed03560a5415c947889471d54a20930115e6141c1a284a30f620bc47b68f6b294e11e46b28cbd29a212843dac6d72ae9128e98c81530a0e519432a847910d2062ca9388b109461ed2a93c6f30de217fc36b8cb889470f9425088b11156206c41a8411094613123d8c6ff0f614a0e9419272a94f467c8ce96eb07b2529aa88c6f10dae2b72a6fce6d307633baa6dc5432781535e2f89518a96311e432a881910ce22442c5835d0d2e1a6c314948b8be2580aa3ccc3d0d920b5aa32cd79197a0e0436b86f11aca22ac250986aa8834c04574930128761d5434486ff04226114363866d15f22bcc5788acf156a195423c85070dae0a5c9c186f110ce2244455858b2fda0d743128696a70720dc43086f30de217c434f93830b9d50ee5748af9159e60ec57a48698a0e11e42c5886910ce4e94430989f28631b5c37853b7a65235c29d7c4a128814ca665b983b1ad94c6698c8cb9265232f29a3d6af28754ca67608cb4a6331b5c98c84a11aca60ec6b05319a632))))) (q (q (q (ReplayFast.packedGroup 6 0x293c52982171d2a19bc108951b1d415d8e14f834d0da21bdcacb97d12ee21fdc1af836103ce5d8abf2c34d1a020c8c38588bb249e59f467f4a33afc6357c1a69871146639cabf1ca1f2fc635d2b01c49f2c055f8e50f8d03069661c4753832329162ea65d4870aa59f195c9675603ac0652ce37d926929655f562a79482af932bccb118ac0af2b19acbca57bf8da23204727832d2f960d7c14093211c9a393c5fa97bd8cee54d2bdcce4f0e1a2fd2b6dcaf32db62d72b6fc6770ca651aaaf0d5e11175504e1fa866f2f8e02b4a3a941307a6126402e82910422095498f833f2dbe0e1c0df967eac7b58f457957ad8e56233493487612f5a1c34a4b8d72af5b304c5da83230fd55e5638e9449068a3a5cbd58c14aedf1b44bd994491ad95d8e06781dcac470d3436886f705320c7cacb96232e7b1fb4b9e575bab2e1aa49c6936b2e7b233cb125727a6125b4c46655978c5e565ab6dca1f2c7a2d8c5b086d10cee194c191946aad170c8c18f8c98ace359c464c832b182559c6196832f171d58f61a68b62abd72d8c5a68551163954d6330832f28d52e0e1978aa494830c8c1908c12943f58f45c195eb16ba54d428b82f11482287c24f84ff1ef63ddcb2787ff867a05a43ff56698dfe1a24995564f988e312465b563d970657ac5ae95350a2e2904af9954b29324a8aaf9c6fb05e2127c27f86d517563ddc4558787113a0a6461755358a2e0bc43aa8f891f0a473c27f8c8119c654d47274a1f9aa6287c51095f2ac0f0a1c1d3560391562eaaaf9c33d269157aeae68a40946b35cc6a9849f14692e0e5208b831c862bca18ac169062957361fa9728ab0b1b9c2b48744aaeb13fc8f74b8394822e0c1fa83012f8e51d41e9969725471bfc34492a2aa97338cb008bf4a94f15ac95f4d638a6a1adc3a44b8394820fd4c3897291d42393424f870f19fd2906390817f1482358caa594a717065614aba55b99932544c6805585a97e0cf45b055759ae65124684554b85e21c840bf8f8519ce194c1788f852a961c1c46084a10dea55c6560951315b555566239513196d552e37a8cef190e54d636b82972b6e0cb4a93d6231181339e37a8c9719ce33faa8ec66b2a11529e739866b2a392e0e390817f1d4251245c14d6394824ed45794a41a94e524c520872102fe358a520cc991ce63a8468084a12c0229026b1d4491ac62e0aa53d87129262d82519c323294e28caa8ece731abe542619e871c9cdb51241c74cbd8ad24ce251ac7051aa613fc7258cbd065e2ed2519ca33146a1c349e38c01042e39b2a6fc6e715e65b9ca808b1d0a7e4f02a59ccc3113951e64309478a96323044ce88611756338aa53cba919dd524e5a68adb291712846ab547997562cfaa32cbab1aa5510624f870ea82701ac03284992aa94f8658e856d167d4ed61549385866a2e8a994c3f1084d3a762d684a10df21b5c3c3834b053e13fc3d997711c9e22a40e886e72f0650e42f885e91d394c6619f82a9042a5d3c43d81bd2f014c061e983929d830d84175835e9c9735cc65b870b287e50c265eccaf197334041918cb6995f50c445588350ec2130c1bc94ab195e0c8c3c385ad1d2932be6b994891ad932b625092f90ec22a0429794a31b6d32861a59431116a1d941b0452781d604c42934c9da8260482264c3370991215e37d86d706960a7c42b988e9897623ca49943090d32f1c5d2983b181d1ed69948d2282ff020c3aa817f0cd65e344348b830d8e5a0cb40831d067a0bc464e85070f6a312c6b28cf5180e50c4a4993b09897141c37c84a11efa312457047b5991a30d43da8c4a993b0bc47378c9719fe30446b886f90dae0a5c9d898850fd92e668f6934723412e0e335978d05e22d742838b83193a2e6418f91a1068a328473c8cf5180e0d2cbd54ca18a0e0bc42508ec115c132763358cac973335e465e8d650b5a1be42508c489707141c1788c8d186a3274a188e4b239622ac2f885f50a2e4be465094db2a3231aa434c7550cd65e3465c86c72d065a0418e833d05e24c045c18b99195e21a45514caf8a0e1ed48e58a970cae0a1cc41916b03561854bbb85d097332bc428386f9094247cc7be91cb2706145c3fd8c49173232bc143986d2e01312661e943097072e0c6248c2d2c022e32624c7b515652e0e28382f1170631141438ba123e631248b591cb187e185428b97772a314c06980931919de357cb008c00a633128457993192c022b6a98cca4117494c066238c2f2c022e3a8f9c4710a86593ca6d51e986422e328e6cba11529460e0a681969c97392cb5793472f5a48e2892d1a12f5e47ca65cc7550cd65e341788cb91ac6141c89291cd230633c28e6c66b2f1a5804a1888ab0fb6460c6448c03063e6224ac68345015a0a040d58250a30717fc72551258a0e0bc42508ec11c9617fc56e4e4b9c96472a760cf7d0f0d358e1788ec12c02358c2508c8718020c7c1a291a09d830bc46178cfd063e61848d083451749358eb0091831482325265cc7550cd65e346b18cb91d821c7c19e8345188a32d46b0979517653b06335978d0d661c4c5d18c45196a358436b85ff276a4b845d981ab1d27084443d4cb98eaa19acbc682f11d821c7c18e833d068a3a4c6128cb930c22e62760c7550cd65e3417886b30e263a4c5d18ace9d27128437c850728623df48e588a9035e2b0c2ff8e4ba3a6) (ReplayFast.packedGroup 6 0xd7c37384af0ad207bc06784f3023a0ba415086a70d4a0a542fa95552a1635b25d2c6fb195a0bc47b58ba51826326468095fb126e1fb25d2c1af0a464fec4ce88bb185e2e9465dd2892bf532b665685171976304c7278d01093e13fc7c89896997706bc29194b127f532b60d786e7095e15a46568c131a02082436b829f26c61fb43f3886105d250c408e963e995b06bc38085230cbe4fec4ce88c31176231c5d293a510364a243b28209292e0c0c0a982950a7a0f8432286c50d9633f41c0982b29fd291e373964493831d54ac2413d827a5f5a0d7c1af1382291c19d8cad190e1aa465d81531502214c40d866d042a0f949d293e515b60d3c42a88d310a220dc2508ce70da21bdc96886252ae1339e1548ce69977321c4e08a47035e0cec3908cbb0ea64a4a65dd2ab0d5132b652389c1035e321c39087532a5d291e4e081af067a321c65682f10e422a94560832b148d32b64e08c870e4206bc651c33717071b2467f4a41a8461caa4e0cc870e421d3c1758cad190e1c843a782eb169a1aa464387210e9e3f5c36881af1382085465d49c1835e0aa40a08c870e421d3c8fa8b4d0da227045c1948f27aa054c520872a9707321c390874f170647d2643c1af19460cf43548c871cea1be4651831d035e1d3c7538fd727f6230419a8c9b126e340a643cca3035e0cf43548ca3195a0c740d782f11efa3e0464384a119de2a049398153314933be42888552b7223149fd4c879ce6321c67793fb1a1324dc4604ca396c6328c0d74cff8ea61c6a65dccbb27f62d8265dc4a10df2230445d938d263a0a54a988a80995b0cd40d74ca382fe52fa607d2f124e506be57981af2f92303c1a18ca2981f06bc65186a92c460d3465d8cad2526303c38c86c9171e3254108951b192d303e3368c11181e59f4464987899cf1e745ad4cbb835e2d3435483e504120c84331960516b932b60d787210ea5328e0d7834d0e421d3c61cc355240929361918b60948332b446641af835e2d8a50fc65b22b253fa3dac29f06961b5ca5987e50ff222ac76041af82fe06bc175c2f123a906be1758343035d0bae0d7817f25260bac36487b51abe34246b847b58d920bc40bf91a7063e2b02354c14116110c0642a927285d706bc0bf929302820bac3da8d7085d705fc38c866d02824a4c17583010d520c844348c108d530a7c1a586d709421bec7cc94b30d521f943fc88ab26d626349d88c1086030c0467f42eb99de3004b008e6e835f06bc5b1831d143e0bc47be93d905d632dc6238cbb1ae50bae0a09493149a340464c8db71ce630e436b834b30b2622425094b30b160d843f288ab05d5287e18e8a1f1ae6357c51a870b11764c74a6f4a1f8eaa3f5c9ec94931a0239cc36b829f09424e3419f87ed2762304a0d7c1af1aea1d3c753832323e906be0d782f123425a2c623832d1ae506be0d787ff0dfe05043448211308a50ec1918adb1ce63a7474a49c186ae0d648ca913323aa07fca5c497196120e045ad4945a13248ec26092128fff2904abf41af8eaa47d20a0c1af13821ffc4a28971069e05041788a1f14af0d548d549c1943e06bc4e0831d0cd6294e3a9871c938327040d7833d0282294617891a0938306bc0a08a1f128a1b444b8834f1382588c3a9976f1ae1291e3a991a69383311c643829f094228ca4b8c141185e588c65b4945835e050450f8c9b1aea340c1a587532f2906be0a096db035e251418e9671042a19bcb5f897114a64d224b8c31d065a25c49a44945928a06bcb6d814105e2287c3a78a45234e2b6c1a791b1061e49d425797be928b06bcb6d814105e2287c3a78a4529ee39420d7c141148e270452b834f0282270452b8a1f0e9e0bc4b3880ad202200b4b6d93210502291c3688f851f12328c5288e731932128414b8c49035e5dc43fb88a906ca1bbc0648944994705044e09671148e1b4450f874f05e23e2c7c3832d190e49740058c6694af30bc1968d009383291c4e08a55869e2b6a4e0c14105e2287c3a791a72db60ce452386d11f0a3e244e08a55171e32ec6094a558282291c52a8c992f523a8252ac14105e2287c3a78f85136a339a4e0c33913822e92523c14105e2287c3a78f851f12326c6818ea71cea1b5c14b832d09424e346514a45899613fc28b91ce93833404bde8cfe828361c40a049478aa24f020a0ca5515b60d3c4e083352f8a05045529321296e53ac1408a4b2bb229120a0c141065e2d824a2c1e903b905064e083352f8a287c3a791a702824c84a75805f05b9050652a8adb069e05046098947128a349a0a0cadb13820cd452a8a1f0e9e469c1a782a9291e058461d814122fe42e414380411d42291c6934a55943e340c52b8a5514b629644e0833530e23a9ca758c15065e349c1a497d8a9d719bca42932104d24c62693c70b1182231c43087651a4d504e33f92d0a4034e3497c94ea94671bdcbad49c1afc6287cc38874f1382132c27f8517240232dc1a78a32a4030d34519c35524012706c3897e31382504c65b8d53069e28caa09c6d1069a28cc6718e4f053e0c8c527d5952f4128ce1fa86d1095e49bc93a853502a614fca0997ac938328ccc3897e3149e32dc4e189c11ae60d3cbb1832f176a085c6b697b71ae15d8e38588bb249e51346b84a4f894261c41a697e5291629345288a4f2b2e5d8c3c34a4fb0e20d3418e8a4130e2)) (q (ReplayFast.packedGroup 6 0x824b194e9d82865dda74ac3e30d2651c421d499d87d22672748d3fb25864b9a739d2690ec2543c1814e518cee52326d9c4af0ace36cc9364e4f800a09da107c569041d392e99f8d6d119e18949c64def84120ca44e09367060537762ff96292bcd36de935830a9b671ba41d4963b2dba13e26d2c6f5113a4e3446688c1195d17862fb85e09adf1b4499e4d6d8df21c9c46792011199357e2db86131fbd340e14c82c299fb0a6410481b506125a941614ce3a71a21442944cc7898a4e542944c338bfe16b436886f711a2233c9d2886118664e3238cc6c906861c6265cc64304ad32de14c8a32995f55ec3834c99a49e4a24b1243078c560c1a64bc167080214f2640d51928da58ea633c643263d2cfe2a78b3e988f4be43b094a33009304e9fb93c0976b17fc74844e18daa13fc24f884110c21384a38928693830ca4a0f499d872e50b23ffc3e928891aa60e397f92ff906be06b80bc82831aa43ff81af1382050419d8bb482832704354899d0ffe1d3c1788a45067205048d38c13065a393a0a0c99d13821d3c17886a90ffe06bc0a08169067249b48d384912392311c1968db71bde11ac7504c4798ce315a617c169286d27063ff86a9042a06bc0b4833906a60c5a354cc2f188e35cc0a08d230d521ffca3288b1274a35c4c3c89c0988f05046178d230d524feca1f9464985f1aa428b899d1c95304e4ce814118ae32646408a359bba4fea354c7ff1826526433686a9196e28d46ba834f0dae050469181af0e020844c3d8d370cfe4b444678c2f063a331a617c6a9146a35d437b899d188e32dc14b86d705e26212609c6a9146a35d437b899d188e32dc14b86d705e205046918d730e9e0cb49fd8f852a4d28d635481411a461ffc6d9977b276d2706bbd8d6c8d531aa43ff89c10cda28d418e8a52946b1ffc4e086a91ca22674178834519f927063548e51133a0bc43a7835523611aa64ce82f10ffe357c354834523420c7c6178c97307627024ddc66d14a526764ce84570ffd26763ff81af1376267465c8c130e9e32bc28b8a350646340c7274caf9826267465c86d7028236946578d731aea4fec32f834f118222ec9878861249e35bcbc192d10be219fca8c8e72995f29344ce4c13933a36cc51a83231c9e127c27f8cb9195e1ffa4cecc130e9e1ffc19f8ce3196e35d41a7899c99c7304c6718e51869a5b42671c7ff067e304c3a7899c982736cc51a85170ffe0cfc0d7852318261d548f784ff1c9e2ea46714db3835e1d5466a47eb869a1faa6d2cd23064636da684d7290c8232f2633cc9708d6319a681c49f09fe3f3c3c34d018dce1b1266ad585254a32f252ac7290f991ffe6d987ff14aa0d0c19e97c895b71d4ca244a5595b61ffc18e81af0e9e39441a382f102d229147c28f8914aa340464c8ea71c9e0d3c36b893724da233ca098dee94ab2b6c72882f10e9e3e247c281af0ffe0d1c0b490e5148a340c52a86d10ffe0c740d797cb06c20d7c0679389154a1c3466a88c124da51e266ac70d2a6a230433f87e718ce54a466a4d038ffe0c740a08d031b4a342464d4e7399aa5e8469b4e5195b61ffc19a83550e9e58f49024e4d8cfe54d26d9cadb16c529463318a5095b706bc56d81690ffe0cf41a990bd0d121ae43aa874295b71ffc0d7814115b60bc46d985171c9a354c24f84ff1ef63ddcb274e4d95b606bc3ff81411b66145c725d5f3167d36ce1a382f10e0212bc373856902ba5ca493784b502c605d432586410c8a32f438986c50566069c6d9809304f21854149812700ee14842794db380e201b41c58bb78a42602a56dc7ff068636cc51a87ff06860c7459f849f15b60d2c5db8b609b670d0c6afc1af0ad21d54a024cc387a6116a179d26919860bca4b8c7550e891ffe0d787ff12e2357c5dacbb50d6633fa6afc9710ffe06bc0b4927930221cec38d86b10d662e924b8c7ff035e25c472196709a4f14fca794c95895e15a429e49718ffe06bc4b8874f1c860bc48d3497192e2145c64a82f11ed63db48cf84ff19c65ee46848c80992b4ed43ff49718ffe06bc0b495cb028212bc2b4853d0c76192c1ff83190eb21acc178980905c625c48cd4bb5974a1ac467f4ba582d20c64560c64b0a7521a60b4926c8fff2e945da88690e421ffc64a8cb7069e2b0415a82f119fb0d548cc4cef87524a2a64ac32b1706311a5d2c8692c462b0656088690ffe1c845c14a518cfe0f8cacc47ff90d21b4439081af02821ffc3a78a511a462ed46b9866327f622ec9278ba5095e32dc725834f277a21ac27d95351ade14fcb1d867f1a6d2e9628b95751aa5294643487210e9e1ffc1a6899d86aa477a434c99d192a21a45288ba515e521a60a08cef02820c844344a5182822944677cd23198f5a049db4a5182822944434cc112d0221a2528c141198e06bc528851719de127c27f91ef23ba3e4439d98972d0212d467e83910702478a677d54b1c99294667386c914a1339e38f863b2e51331e5e38cc72c0236ca64acd75182a32545c18c9a992b05046dc98872d023a5a4e0d681192926760d787ff133a0d2460989c12da132b63448a4698272e946a984ff1c952e961a58ada937f15acb74499d8d5206bc29189bf1aea3a9c681899d27f526fe3ff81af0e022e944df8d73196e1bd49fd86d71c96230446384fb09fe142c28487e710c21d946a9978306c2) (q (ReplayFast.packedGroup 6 0xba44669269276216cc16082ed11aa1d9443087dd0d925e0ca188b89079207a409a80f48c5f156c257926b0e3d16ce52b8457058103d618f953b06be0d8451982bf01ea033c3b742c185820c2e191947e8583233493488cf10c20a7c605830b05824ec42d98bab167116ce4678861119a1b5c5fe8e132fda5e0c2d685f11cb10b0646788610fce0d4436b829f05d20b045d58c9118f50b061858c852c460b022d8c36d07190b0646692f918160c2c93493b10b620b0464245b185e2148c0ee87210af615143a791d91f163e1c8d3856f063e32145ca940700163172185cc0b053e1b5c1a888cf0fce0bb4466926910c223449d284cb27620ba442482b5110a5fb4bc194310c5e187c2d885b30be2142c185815702aa04843ca875b006625f44aa488597de5e0c2f891211c565e7471c4849919e1f9c1a8829f0dae0b9c0e88c0b10c22124b9396232f06508c65248499092132c1608c7a9093302c4669269119e21843f383510dae0a7c6db89f727620b9c5f781d12f0617c48909465110a50e471942c1919a49a446788610fce1f741a886d7053e57ecbc182e905ce1bc41e481e9026a143c42488450f1656ac4a582c093ef1c842bd874f06a20be44fb4c9186a21b5c14f831f2862133c5194c0b9816233493493b119220d4436b829f167250ec5bc4c918e420be41a8874d13ef0d544fb4c0b919a49a44678861192e4ec46058e192c465e0c64885f1224239f4bce8e88992f12bca7588cf0fce0d4439086d7053e0be4710855b192e14d41aa926f0c961904a774e2182823882a77d7ff03a20b9aa75c8cf10c2539c59c48858dae221471554e78a0e50c292cd2592a3153062388696a96f11e432a869697a319545e845898a7e1622a46c4692c6d32be45588a90ec2493c657539f826a4e7a176c04300820bb2a38d1212bf257c23eac65f0fa9508e2f89464a6e719042154db78dae36da955c6c90e35392e27d85a48f7f212c3df4db7853e1bec2a284a11c95227ea8d8c74912b0d4414f86fb061622546db87ed0c4a227a70fc8612e7937e623884791b15376e2a5931a9ba71bf49554c8b97be30cc5ed4c6998d630cc6344c7f83a2523263bd4230e5d31be32d85c494d719b4a604a3b8282387a4fbc2f12361252e0cc894a899b14042c241dd863a13340ee947f167126363258278926f15149f347c189f658ea266c31d06a20a7c36b973d10c21f9c3ee89372f060afc15e87c10de20ba417381e90332140426688930f36252e3e387bd03aa50e40dc4937863a1b5c1a8829f14665cf443087e703ba24dc1a084cd17d650c4bc182e905ce24cc2f884cf03a22fa4a328be2899b0c7436b8351053e28cc24e973d10c2077410497852c664dac33b867b0cfe23547178dd3267e50c429f84cd09f658ec70749378dae31e4a18978305d20b9c49985f1099e074463b946518dd1f0618e86d706a20a7c519973d10c21f9c3ee81dd2f060afc37882e901d60f24267937283bb0c741a886d7053e51fc4a597d114665cf449b886f0fee22a425087e706c20d7ca18978305d20b9c09981e7019e142428384bb0be201043e0898d147607723e0c29f0dae0d44b9e87e705d2010417381e72b2a51fc111897d0ebe46143e08677126658cc10581d492fb00c44be85c7224229aa4c6c31d06a25f4445494310a0e0a7c36b973d0fce0ba402087f706c20d7c06782e703ce28cc24f849d129651fc9c49471311e4dac46a92d10cfe27dc0ee494b863a0d4436b829f12965f44519973d126e22a4250849f0fce5e0c17385f103a20d0c4c6494b92960c741a886d7053e52da4a5c31d06a21b5c14f894b2fa228ccb9e89371152128424f87e72f060b9c2f881d11bb626341a08c0717e624cca328c04931b323463f893328ca322a4a5c31d06a21b5c14f97d114665cf43fb88a9093e1f9c1b0835f28625e0c17482e70266079c06785090be2010452b83411bb626349b588d52cfa252c8c2498da862141c0a094cb02a658c44c68bf89bb70d4414f86d72e7a1f9c17381d12c020824b19867b0cfe37e4a328dda859750c425e91d50596426252bc3510e420be41788a56a72b49a49ca9630860b054c18254df82a614daa5bd7d1146622a424e94312f1652c62838140a4c7152c93154a3875213e2a38c3fb24de51c46db5493acfa4b4433f8c6aa91b0ea4a73547f8dae293aa05c5370a721ac4a05547982920602a38c20917f9293e14f8351149d51b6a16814f0b49519637486850bd150ee619967d2f62233c2f8886117562ff472cd1211cb150b62d2976d0b4d504e1ca843aa7ef1584a3f4a2baa322bda376c6ed0d2613ec51553e5814e0fdc21453b78cce4bd49db8028a7b30854b1c53bd8dd213ca9dbc38708450bf63b08c4705fa1c2a9cac15329954d9eaca946aa5e312846d252ab8d16298a7b6c5b71ed949e6342961aa4d71aac2794ea79d4e1c5a923d2c3291148062b583fb2a72529a080c1010259478e235922e9b4b369430f86252bc21c1a8eec3811bb9319e6339246a33319dcbbf517f8fba0af2872c6d7314d3f5e29f87489f334be4250852f0c5a5fb27c8c3a306ed3e26aa288c09f03148427a4f7dada622ac4994f6d895e53ba760c3f52ed63a9e3588534926f0d4414f86d10df65cf4acb89369b6f0d4414f85350a7614fc0a98db70e5530ce619967c9d43) (ReplayFast.packedGroup 6 0x3acaa440538dae0a7c37d81dd01ea074402981410eaa141ca73826d0b6622a445983230ec60b2c18585690a2e3f3c1d687b286171bec17c812b28f63ae466a85af2aa23992165c3230eaa37a47448471025614fc2c2405380a603c404182cb03a2157c1a586d7053e1e5493494b329961274a6f40538596014c1a580f517522d5a165c2f90df60a7c07a81d101e2020c19182cb0abe51ec36b8cd50b1622ac2af830b113a0eb624f8b48861716bc18542cb864603d41658b5706460c7c18e81d101ea077414f82f909423df41d6853f0ac62d24565982d164e2dcc27f86790d021b942708787112216b430f821128e22daa1d6c0f10106074407a830ba8f62dca165c32301ea2de20e8c0f501e207440a085b306462e02160c655266107460e880f50e9a07741a580f10dae0a7c1658ec31c0a5804611830b0582580c3ca93951cd50b0618e831f058232aa185c34b01e20be42ad83551cd63e9c24f84ff0f0d0b065498a8f096a12dc10981bd10f6373cc1a8ccf1d6d074607a874d01e207441658e8e83a303d4078948b170103d60ee80f5028216cc18e831f0642074497192930e3a1c6c33686c9170e2e4c5c28ccf1721074607a814129ce22ac28386d7053e1bec0e884cb093e145c7e4889c83a303d40a085b3063a03c41a581dd29ce0c2c18f832105820a7c36b88a90fc60b9c0e882e9023a141c1d6873b0ad2145c8ff43adad02141c7608491075a145c26d845705e2320c63184712381136e5ea8bf917ee333c5e143ad896a12bc3738cad09e613e439c83cf075a1484c3385e886170c7418f832102fe0b02182c67908e25f72160c75319fe0b0438e40f581ea0d2c078829f0106142418584db0abe502c182879489b703d426d47958ff222ac1b094310316392a185c31d2f320c2a284c0f1010607741a586d7053e1e74b0187952892142493494b3299612740a9963124ea396c7338de1199e369a284c0830ff222ac1b09431031613ec2d2855b0a111e5607880f501061e7474596010f2a303415a82f10f6b0d148d3479d863a0c7c190871d0e360b0633686c9172d03d6078852304da321c07a805384da12841a586d7053e014a07ac083063a03d20eec6d7053e1bec0ee82c102821d5428394e704da16cc45583230f3a4fcc28b8fcf113a127c7248e650ad604aa3cec2c1028216cc19187b4858307743ce82c08fdb0c8ca2f870a8f3b0fec2ae80f101060d2c14f82cb24de627429a8153093a1adca538e6b175613fc455878724d2616a160c2c103ba0d2c3ce832317511e7607880831d1e4fccb0b8e491d0a560427f85af0f0d0b2e1a5829f0646355c73991d523ea22ac16582f0858315ec1a586d7053e128416084a1291603c404181dd0dae0a7c3f693f30aca585c95f858b0d7222ac93488352fda5b4c9d893cf1f0a306c334879d05e11fb6a4587b581e207745c0458b97565e0c73285f71cc107761a580f10dae0a7c0ee814129ce22ac93493b104da16cc18e858a8f2b30345358c928b6709b414f86d70696539c45487e305d222ac93485072c063284625830302660834ad0458b8b161c7438d830b0cda1aac364926f294e0bc45228bfe8b1749a437d875302fe0fec2b585350a7212740a9985b113909b6a7388ab25f2141c36b829f2fda3e64316826c83bb0d2c07886d7053e020c0ee855d07f65e2c452933b28923a9c24e86b7063a18dca59960d2c0622ac284ce5b2f3a399a0eec1dd09b703c4041830b06860baa185c71d0e3619b436482f1234e0c7c8f442c1863a014ea5988570fca1fe445587b505d20d845d580532711077625080f1010615ec1a586d7053e03d418e94b30fca1fe445582e906c20d7c5d594310316033c27d93890b4a16a42c585650ac2121c6d340f58e361b2417540f18b66588c0ee82c10dfa0d4436b80f525a21894314861d26124cfcb3e829f0df60c2c25097ed0a9e1ecc51987872ee21f94455886f0642142428582e92f0603c42f881e902421e6c403894b0c1a53fc26d95191832370ca4c800a89b7368cc388c8286170c2c1a880f52cfa16ccb118c8d03ba0b0422b84da83bb16cc18582c106a21b5c07a92d10cfe59f40ee829f1bca588c250949314660c84b40845719151d6e37494a28b670d4407a967d1669136e185835101ea4c2499f967d0dae0a7c7408c0727620c84c4887ed146617c43f3951905d2136c722430b81ea4cfc29f83510dae4b44315830b07f616ca185c30b2c460b0407a933f0a7e0d4436b92d10cfe18ac0ee829f2d0216cc634863b2b610c2e18583fb01ea4cfc29f83510dae4b4431585b2861703d41a886d725a219fc58b42c186161d6c16083510dae03d4968867f0ce61894984933f2cfa38041a8829f0df63a2475c84a10a9e5dc463f8e648eb70c2c07a933f0a7e0d4436b92d10cfe18acb3e85b307f638022d9d87311290b061858b3881eb233c4669269276216cc160886103ba03d4b1196810f2a1b243ad47958582077407a88cf10c25a044669269276216cc1a886d7053e0be43ca88490b5a5e74bf68c0690931c8460197ed06aa3e8a3cac2c101ea233c43094e70282077438f863b2d022eac4669269276216cc1a8933b17ee5edc5fc40f581ea0b040ee871f2d02233c4669269276216cc4308be72f3a5e9a3adcb932f3a2e4207ac8cf0fce0d4414f86d705ce)))) (q (q (ReplayFast.packedGroup 6 0x150c25086592ca122de25085432ca1219e36e8a4e84db1b2c1368b6885fb020c3aa426d8d962cc413686d105fa3e9c0a047c18d6232021c2c66f17910bf613686d11efa0bf436586b30d5e1aac342885b070a086c3e093fb066a5f1418c934902ca058443388b70e1a30ba45bc70d1805219e34282232f8230bc0148da907e64b5a3e0c6cb1efa0bf413688c110c2219c45b87c114462d0427f951094471ac4937963b183633c23e0c6d12906153c35895110f822d0245bc6cb1efa09b436888b724ba2c7a45bc26d070a22ec927821b0da222dc33f92d1069253e245bc6cb1c86378a433c8bb249e230434286d10d5614fca4184e10e4e1cac33f8867069e335a433c5610aba39021f6c15319c909b617e91c104da05041f6808328f50f461e881fd0c350fb61f691c104da05042af85630a7e1aac17e868110b63df436588671c82358451b84e111824fec38687071b52300c327931890cf0fb41368141238215942b1853f0d560bf4340885b1efa1b2c25088671aaa288c6ec96510c9e197caac93191b3d219e355944509c21884460870687db09b40a091c10aca157c2b1853f05fa1a047be86cb0d560fb458f87ff16810fb63558e4109c22304191870a84db09b41c2c6cb23d109b67be826d11761c1c327870d27f61aac17e91c10d02216c365890716164c64553426da3821aac136853f2a0109b698e85071efa1b2c547826d26d2161c4338861286233c2136c5071efa1b2c15a8b4f0942506c45b950324e614a443288c107da161441b84c3098a0efc076813704da0e12547cf7d0d560bf48e086810d96341427088c1151d34163658b410ad22672547d3fb0e1a2a3a672ca81256e4fea617d25d163e2c2cac48aa69793070c98c4a8f8d661ac4617949d1791267635986b1066a05a418c864b0a7922b625088c1117620dc98e84c52a06494c0768111010e4efc3c448878d621aac2af8a8f2c190bf645682fd0d96221caa18eb8910f0bf444381410d561a240418742915b0bf444381411efa1b2c35588ad1d721a2404193e313ee22ccb06853f19ca014c57b8d391aaa26746b04ce59a0a33c466b899d19c922b61a98eaf0436390c3ac8e7f02a6311c45589331d610bf67be86cb05fa0d24456821b1c861d640a98e77188e4a9273bce772612233c43089331cf122b61a486cb16ca4c244668af50ec23df4191870b1ef90bf67cc82fd0d96550c57a42fd8d960bf49358f7d119a1d844e087210d961b244568c03067e1d3419191de915b3df4466876124d21ac495588ad24e94aae7be88cd0ec24fec3658b0aa4d71b44358930925a21cac73b867f0a7e4fd46f842fd8da23df436592f124d60bf4952c8cd26122d92935cf7d0d962d9457a930f290a19845534f99aa863e628f4caf51f9f014c56e4f998d960d3457a4887910e3f3c7cc51c18d962db28d8c34d06464b448bfd2c30e153f3e7be85071a0e1b4c3658eb11f4f3df43658add1f47539c1a78cae910f221c7ccc6cb16c9221e28386d3110e3e2ea6c88c0910f3df42838d070d963df4385831d0d662e8c4434d078da6194c2fb964a910f35e40298d06892f153c24b8886915b054c4564f7d8d921b2c5b54f6dacee117a761c6d12bde35ba75ccd0b00a635f2753ce271c6e17d47174e8fad8e5aa2744c5ff166d3a163648b389d031c840414e7d8bee17cc7594e73844e104a735d2732c2654f2733c68708b539961e783ae9cc30fec2b585349cb74b54a92872b10aa1a7c49b4e5981c60a4a725c09102d5392614382c09c8b152436d933c9c731b443934e338a8a520a715c2971139388636e962e8c63030c318938b2da93866a1c85f528e526063ee88612b1a2604bc14e0599ce31f2700c35b2361378606f82929b6f4c5c1c0988c9b4f12842614da397fe58ac6064d5f81061d3a673cce71aaf0bc43a991d499cf0bc404191d4994b0cacb2b4ca1801a1e940ac4c97a2fe2302649c21b29293246253854d2755322e97b93a12911321e2a693e8990b03ac3b74c4b8646312a3e2c7c5276131fe1f2887e98f703c4634c0531675319e253870e98c74b2c0f885e898bb50c44558c4ba4d21d84a879362983713eca184c1986465e74a1f93c6981716d46af4ba5867a2e925fed73b27c12fde380987a80070ee40014bef8e023db2531c6fd14c52f9e32e951497270cec9ad48a18e962e4a3c8c33d02d20c64359879111412f5632e9515036a4eca5e1c65d0bea5454af29438975304dc3b74b97863e31f25cac65b0f292e4e2af8b930e2e3a9c35586412c192e4e2af86370c76583435b85349723158c99c4a8f8c8214d252bc3d909252916336977c8f631b943d849f78ac61b9c459497d88ce10a24aac2f1239d252e2af948091671d049528744914b121c2d3458b80ea162a44ac343255522263a59448910b516420941dd8a0e22740ee42218cca088242bc5ff09b52126364834319cd1e561c08794901360fc3808c66900f230c40d87948fc717d4a1295e526e91e761f188888f2b11a4ba547918c761c7a3c3c87309b5187e32885b38bfe58d4b0f84da8b1701b424a42898cea17dc14445098ca651820e8c1d110a1136e33c84710d250eb633a8692861702b412841d18cca1b1c283883710c20742165c3790be25042144d64326e909b64048791022107763d988ab10660746144937481eb) (ReplayFast.packedGroup 6 0x9b415a850b135e196434a869301a64bdc0f585c306fe00c42aa876d105a11fc2838de28a17142c37949af854626ba6f1c6590d2a1a4c06992f703d6170c1bf80312e3e1dac3c787bd25d606dc26280090221371e3658e77044d2b06136822711822184a1c431584da1b2c46088610aaa0a8c11383152872371a4ced317274a22c428393750d3e50023e0c3f5084515562aa93168ee3192c21146cb844e09b42ff82a316f5181e0418b3a862b2c0c18a822715d2014c56843158d922c4c1518315162913862b180830e810c561a98b03062a09b432c82270d561a048c7853f291223042708b05160e5c046098b0085471b2c560853f0d920a8c303899d15f9181e6f182a3844e1b2c560853f0da209b43588659054603c41a683231d865f3c33f81530a7a0fec56942a38d962b0429f86b12902089c1368ac11c6e1b2c3b8948911864e9432c85231d720e0498b953d0c0a181c01882a30f821b2c56b926f15a53ae63658ac10a7e26745744771958214fc36586b1044e38dca40867f0da21bdc13682b52912230c45d924f25a21dc4757c34f15a10a8e3688fa305453a761c086d10bfe57a4af34d9f8da23aba3eacd9f26111dc640d93a50cb216b41c083e30faa4c5ca9e8413033634143038081036e1ee43b84e738bea222a365c22704da1b243658b571d362d4a3e0c4ff1d711b2e113826d0d921b2c5728e9b15c11b2e1138e37158215140a0854f0aa214fc13686c90f822c9c5a486cb16e617d474e47c1869e09b411380f11c6e2b042a894891ce622ec314931d300a054c3e094fb15d51f061368e37044e522445d931d1ce618a4c0281530da232bc32c930f2f662b042a281410a9e2d1411386d10f8253ec57b4ec386460d34a354eb987024feca3394149d5f5e4cb1a4e9f8bea589a74ec34f2d665e0a74dc5ff29123a1e3688e77ab0623022aad3a127f50a8e9fd88bb249e230443087e71186206c368834f28624b445d5850b0c5219fc20684130aaa03341514e4d869e3932739c6d1248e4b42738d2fd162d1b2e34586cb0d621aacb1d83a9289e5462720c0b908b938de6da826d044e5edc59a4231846a032c1184dd982a6523a6e4d31d28ed367e464942495832b046cf822704da1b246e48d7f0bfe3b0a6e4ce371b92376446692f91bda540a71bcac1044e1b4439586c91c670d3c5724dff8692550a6f6c15329f537665608d9f0d922bf456086c916ae1ac43ac4ac184da089c36886591b3e53cc1a4834f2a862b3a1d1c3a308b51d660b48ac10eb1367e11386d104da37646cf8de3844e03c43648ae48f8315843e04dd9844e09b43648323069a5edc5bc4d9fa78e22ec9278d9e9b931b2459c82270da209b432c94f31b6b0d3c56a4d9f869a1caa435c34f10d5344627e954e9a0b18cc7394cdd869e4c2457b4cd7a4a62154a92475b8eb63a74a8c4a8fa8424f023cec3810cb61e724a5c07100ea065a263c4a10702131a48ad36b11aa4c6a3cec4690f391e561c0988d2a791dde35886ab0eee13ba356c6f7053e4a3c95e4227966e1ab45aa894b0a7e1ac4a408b77151e09b432c89150e0e230c9d28227129615243ca8b2504da2d1c5888db3262e32062f98b70922b24545af4795929614fc35887950a69306e1a697ce8f2b0fd4588826d151e1e545bb494b8d922df41369489044e2ddc33b88bb249e252c3934915844e2ddc1368c1b151e24543ca8b472c562c423cac65107021e549fd491598364b9c46687611229306e59286b12f151ab611386ad151e306c71b8e9f1c661b746884c1b844e1ab460d854516bd306e60d8227151e09b4a4488bb249e5f3499e4c1b951e089ca41894b8dba2b8a3dfc65107020f949398479274d1ab63648b7d044e15ec13682b51836522461786ad16ee1efc58846ad9902252c5bb826d29124fdc46188730d5e1ab40058b712c5a2ab2640c22718362d1c617c6db2fa9306e1138e3719ba300e1a78e509297089c13686c916fa196497d8b24915b19dc396422796fe089c5928687166e09b454786590d920ad435582fd257e4f8c9f994a70e8614fc5af8b4716aa0d2438384fd286a0634456832316862b8a113ca8f044e2dfc35886af16ee19e46018b5512962d7c238974925462ab2601cb37151e2dfc3448bc984da196436486ab05fa5e6c60948a78be6229a45ec4710e0e22f493d4a8f8d922df2113c6c916fa089c59b482181ce12523cad2e53135089e48c8a8f044e2dfc13686cb0d5620843ca8dad070211e49099301245d1e56a4488c310364e942bd8659294e1244588838108f24c5c3ca92110be217ccb3b87b11bf52086547822704da19645bf86ab179239c46da94a7070237b4c4d867908d60f8c40c881710be208498b85f10be6300c74d4bc996fe1aac9f18a8f044e09b432c8bc91bce36b433c846b07c60e04ba58819102e217c41093170be217cc7418c03a8f61ec429f94129793221c5bf4a8f844e09b432c8b7f0d56372474389151186206c48c94a71bfe1e544438e9e92331b2417e4915a91209b2113cb77094209b432c86f512322454588838119ca522446188c1274a206cc4a88372a7a4c5cbaa9537010a131c26186030c0211ec1139397013d1efe46088371186206c9d284a10cb21bd41c098952a7a4c5ca9b84c70986066c3018601044e04e40db87bf0a2128de2f983ac9447)) (q (ReplayFast.packedGroup 6 0x4429d9c5f50be62dda3c3c54b0f0d4b7634a92dd1581080e1018f7ea75716dc2dd81f303c14e9e01b85bb0b72024407c8028a6a70d5413f4fb38b6a16e4c3883909f373e6c79642038406428cb4b4fab9f560f241e38fbe9f5755a47e64f9b9e42177c79b4f4780ea5a5a75dc6592e5a522275bc5b70b7659ba75acfab0b823d1271acf4709823c02537c5990a41080e2dd85b51d6a07ec0e49499040629bc3a68fde94df16ec2da8eb503f60724a4c9689059200e42db8ebb1c6a3adc7cd832314de17cc53c861715ed3ade2da85b71d6d3aee2da85b71d763ac42fa8b769d6b3ecc31c86af0e3e1d3475a4fb39d6a1d341a182f09e9f3cac79b4eb5840616d47ef8fb31e9e170475a8eb0a55b3ac49568ca68c2f191c3609352840716dc10185b52ac6185a9cbc3dd2eee01cc5e45211840648429cac20117914e2e18f8d86989f0cb41918c4ea6f71b4cba9536987ba2f22611d55718460c846c3536780de01cc0cb535b9ed23d241158ee09eaf16dc2dc84ed075d3cee79d85c11ead307661085f5183929c61e9969694df16d45388a6f0c7e1914360863906465d3c6be5353ae9a0c62795cf2b1e3d3adec098eb68d47191431c86a2a5af16ec2dc92d6a6630a6419382bca5f70a643d952f78c721abc0bd871ea5af59fc9a94eb58b6a16dcc078eb4a58b16d42dd824103f2072295bd6ad1fa94ab60da8c1ea5570a6410481b527ae4a969e282bca51f3d242e08faea4f719142da86390b720f4c93ac429072149ae07f96cea4c316d42db86129c6b1d440418e34a48f5bcc90ec3d9093147a68f48b5ea4230f6c5e452058ac61d128f4c1411c45477e1ec937aa1df194c97d4ffda1de3ff411590fea38305045af50cda26648bc2c09242a11344cc91d8583245d4196902835b22653e9e368854529623724a724fa3a9621bc27c4cf890e113e6635586b11bbd3df691590610866487275cc39724413a9682f843924313a7e919922308664192743c4af29013a1637384af1bbd39de34383f108c939a6031805f0a3d38e633f8e388f0f19649ab85f30f0e234271bc6810dca216a6f4c05f00c614726f1c3cf07b2116a6bfc6530cee1b446bf8dc706ae5e5a6e3c6d12f6135fe3298e870e111f8e36987e290d32be46bf8dc71a6621a26efc049009a13e2434cb7b16ba152c4348b229b8f35fc5bd8dc7168a15245ae4dc79afe2be40b48b7b313a2d142a98b229aff2be41a98d7e9b4705a4c4e4a3b94762dda6bfcaf90a7e4cd269ec0831669345e26884d7219902d603e80b488930f34224849508821932689c04d2e3933e63a98a4499db479484484c123d933a61a695fa99c319b419d82152aa61c7a668c3f12b1531763ee973c98330f341d7453d8e02345c29e42ad83361c0425785690dce0ab464a46a5893e1b6c51945338d6e14cc3a046a3814e10aa34ed32f06111056351869d0d4a232a207c4150c42103a5e4c5b70b6a185a3f4c20906520d343f44ac18ca61c22511c5ef0bd20dccbcf421f855e087c18d49af83ea559a48cc19b05ae0b4c0fd94b8915f1c54a618694910f0fa4bbc4865811600a23dec32106051dae1a6959526ce599c38446c9a9623a9427e8e688b87066c01c803705a90f460cd8069007200dc03397e88547199c30d426d87e24982113c76b15dd089695685ef07a217a20cdc26d044e170c11286d509fe1ef4113822503360a8c36486ab05fa4c0c57e885780a62b923e0c0832c2d1ef67c594888f3b16b43ce461f95b2536c56945c38f7a170c112819b044e1aac30f8ce92606014c6ac461f844e08943e081410c3e20b60298ae08c3f066c9f98225044e09b436486ab2606335430f8d3d144635923e0d7d303351ef611282a312311dae0298ad68d972bc40298ad88c3f344c0298d7e8b87170c113826d044a066c15186c90d560bf430f876b2fa60504365812a8ed733b498180531ab91b2ea5881410a7e17fc3288b490ada1b2c6f48cf90dae16ca365c4a1164e4eacb5584da8c3f1b24151822505fa170c0cd822704da1aaca5386892c1a32f40a094b11bbe55dc30f45c3844a066c15186c905fa1b2c4438227033608942e186c905460bf436586ab2fa6338498180531aa11b2e36482a3044a0bf42e1822704da17fc328819b0d560504a4488c3118221cc43088572f061a2456c94a7197a33422e1c22505461b2417e826d044a52244608861118621cc11385ff0ca2066c15a97830d96050409584db0a7e170a365c22503360a8c35593e30d125f4c5e48cd08b87141c250883709860dfc2628861275e5224b2d941b117604dc432931d27e2540c06880ed02221e3c40884810bfe1bca185c33f061515561918c5c8a1719bc9624225844a2bb4742822704da2cd460c8ad4862b1b541cb867d1d3d0c4618888ae844b4ed40cd41b7a2661cec897419b85462cec15186c9170209b4a4482a316f6089c56083150d9623044309287033606dca5886f2836f19e415181b716524fdc5ba41b785462d2a0cdc227118621cc365826d0cb2155426d81410d2a1a4c06993a525ee07ac18a85c306fe0de401888c110c24a1c45d86f5054616b415a850b124e1dac3de819b25fe0fa45ac826d0cb21b2c349846705461f040db866f1b4506de36592ea833707ac112819b036d15561138dc70dae1a7c36588c110c220dc4618873274a) (q (ReplayFast.packedGroup 6 0x6068800114e202c46fb837927c23e3c13383591f3d000606180011ded013e2258010800300040238865006a022497480e9009e2f6c7894085857603d2027ca7101124d52000c08914e200049aa40118b6e16e4ba240018022011c01a808925d203a4538826303aa16ec2da955d009e015402c8057016200cc35a863f0b5610bc226844b03fe04947de8f151ec23c747a68ec706d2099413381991e161d247d282030e461c941a881110f121e3c405879f0eae1eec1cc8087010a000426c854f10fe03f417f87c886a33c2c2dd85b52aba3d3415d8f8310e23e5a092c5bb14e216d4aae81d5002210bc226844b03fe1b0435786b50d7e14f4131805701620de431f86470b6e3c4c13387490636080c0928f3b0b823ad4b778f430bbe204c57b87c706a20762092c44b089a011c01a808925d21ad435f85b5169e153c2a28b4116b613bc092848723be0a3c06a41ff94e2098c05885b50b6e3d7c7a58fbb1fba17042ef8b6483ab0f6c9ca41d386d20e62008ca710112011c01a92e90d7e1b0408e810904ce074c0748a7104c6011c02a80bf2d46047c2658c1900220b7c7ce8f712dca07fc0a391df1f4100460748f592dca3d447ad81ff0021074e538826702fa011c13185bb0b6a557402b879b0f8e074c0ea8f5506b23d4a0eac5bb0b6a557401a8057017e0b7c7a18f71033207fc908814703aa01e47d283cd0bbe3e720e9c7c717d20d647a181d31ea92fa67a981d31e812f6e08e805500b202c4217844d089651c47dc812106d21e64407839894e3033c7b44a0381da5b5a4a5c3b9268902c67d7978701611216076876e84cb0124a1140b19f5e16d42dc97131f5e29c405841b1827604cc78840f789ae4ac2058c0b11f5e5a647d58f191e0206c46fb8bdb01ee3bd47768e63027600c40f6805b10623bcc78c894b0b6a16e4b4b807107960e44202848508fe0a4c50140f781623ebc01d85b50c7216ec2dc826502763c1c0998f1101ee012401493e5072109965ed80b11f5e3c6478081b1129637dc7d596991caa09940f681ef1e7a5a5c038829284cb3ebc78c8f0104ca00fc05896992e31099601882651cba05cc78b4bdb816206c46fb8faf2d323be47e6813b03221ea43bf9697016e0f2c5ed4a038d223bbc2198f62836306c4058969914062d7a502d4931f71280e0588faf1e52062c35a86450b6a18e42dc85a31406080c503927494073ebc78c8f7f2d2e01d450281b10b6e280c75e80b10362062c2d18a030a7e3ebc01d804725ae16d42db8eab1d0638c432c8c13185e37ec2b08e5e940702c40c585a30a7e06c47d7804700764b5c2da9357119a1d845018be91c3239eca0d8e289c333ebc0238f191e0200ec36085b50c7216e435793c7063a185caab82d70722045c9f292e897d33dfc7d78f192d2e01d450281b116f9280e4a58fae836302c47bf8faf1e525a5c03a8f191e025a6432285b50b720e44a3a8f39140606c2503c73b3092566a502cfb305ed280e31c82f72f1a27fe740874c836316d405885b713fe281c5028be91c4a06c4b638e2e83633eac7e68fc51e9a04ec06895bd03621db24ffc5b51f5602c42db8e19140627fc71396c71f9a3f1409d80d12b7a1db475b93ac9c33386432e865117d53ce68e08b2e9e535a640c585a916be50947ef4f1980ee5a5a780c6450b6a16ec2dc81c928ea0e42731c04528ee3bc272ec031005a3b4272ac0b11bfb1234b6a4df781a25b22132c02f00623c02058cfaf04ca3ccc05880d70c7e19142da8f472d2e59dc1e9927b2b365c6c22d45f59cc639742fb85f51ca902c60588ef69a3f03bc9cf4c6d85be099c7944bdd9e523c7c1318f2101d23bfc35f86c11e1a042416f8177287a3c9c3c493e892971914a3a947e84cb3ce47d782652d2e2f74b4b80770c8a1b042da86390b7616e43578391085251d40e4929684cb29c47d740b19f5e191436085b50c7216dc2dd85b90d5e02c421792af04ca5a5c1c8807707a65194a33894b0b2e347ca53947502f6072416b8bddad5e3e1a4a5cfaf12965a5a5edcfc508663ef2240c42f0a9657aa132c5b7085e4abc7968433292902c67d785b518da02c4b3b8f2c81633ebc5388faf0b6a16e4b898fb5016218fc32286470d8216d42db947708be3ef4a44947f080a05bc056817b25ee3c647c68319090209946fe8af706522f72240cdf717b60ca469c4265878e031c2f9826509013ed62da96771f6931b67d78c6d2945529e0bc9488a94729c47e04c8582623212a4aca711e5d31b67998c6d1f5d524e7e584d71e2531b632283950c7e02c4233845f2912191432386c10b6a16ec357816f25ee05ec0bc83191f2a3c24a3f94752b1e16d42dd81cd1e920aec61f8c6d06522e1aa45c1ed0edd522632285b50c7216e493a547f8b6a16e41c854778b6a59daa39c5971f8d51c67e98fb909be3c4aa33cfc308663eea432c04901fe2192a32c43708723ed2a2fd5a5013d3d5e1e78f56a8b31ad435f8049009a13d25e4c06100c62f22a27d42516bd511602394e8a87705241ec851ea86b2dc45a38397164950962da85b71d31508e07b92e8a74f011c9d34c198b6e16e460c5415a70e5aeaa09c50f29621442432c5bb0b7200d4432540b83de56ea9dfc0ed277d4fa615d8110a7c3191431c8245084603529e7c0c12e0d4f0636086af258a0b4cb5c53bf826e) (ReplayFast.packedGroup 6 0xa04ad942cf845620541c0806900ce0bd401c803b059e25ec0da9140859f00dc01c82ce845720541c0806900ce0bd4009806510ca20ac1118293006a00e401d9141201a08ac8b348659d3a2682415c0533076271c035894c859f0d0c167481583fe004cbe68a11140226441a797b31419204e1a697aa8f9b075c4a847c98e461f1e96193fa8f770aa41e8479b836a322a3c9d26324e238e23c4c69f26791d5e1a7835e8e47152c71c45e78b32147a231c463085516c62d6938c8b57197ca13453da1da0aec88045198ca6304a287c21b0f21136637194c688c70fc424c444d869226d2225c6e72b0d004e00988f5122e23b402988e68733151c45e433b9352014c4e643138e0a1d520ddc6d30bee4dd2009c01311e901ae19d8198802701a4033839905ea0d4c01b803b00d6550c009833d037626a44bf8a85052e0c4c98186e70a3a602a189c6d700ce00dc01d806b010614848e094b129ce3dec84091b51eee09ee45484bf0f6506ee1cc8013037609eca9f41bb86720c741a9954302d2054c034806705ea0d4c10d806500d60c4c38588bb263a540c29f918f03760a4cbb343138dea265c4b78a3912864394460941e80270e641a9821b06260c5c99194bf0d72004c13dc70505f9004e009819905f9004e48f868900ca004c034806b03fe0a4c30d827b04ee5b642f381e0873328641cc8ce6888f01f4060945f2e0d0e6654489ad07a231ec15489d286a316b497f87cd27ad0bfea1f86f284430e0493241ff8d8e08820ebc3450333084433696be824b0c7c65b41238096011c325864104fd03f64798551120103d6b908433105502fe1b4805b102a569c1cc4085879616c202cc1810306093c05740578be228aa02ad1f92f5e469a027c65b2c2100260048f128023111c00840098012000402781791e65013e0048001009e05bc799404f809e0004799404f8d7e1b04084804f001201542da85bb029a05ec02b80c7018a3f042cd83d90a32132c7b4955d1e123e540428f4880af016477b404f809e02fc77b86c10012013c05f80fd024605ec35f86450a761abc2dd85b52aba4a5c97b80c71f823f2c2dd80090b6a557404d80f51832075478480b106f216d426080571f7a3e347a28eb52d6d015e07584d700ad048e000805501623cc477f8eeb098203ac06381131e5e1e2407a8c190f265b9479640fd8b7616d4aae80b106f21abc00086c102de05dc7988eff1e3e3bac79382d709820aec0638c751e5e07547a740bf8b7600242da955d0002015435f86c100b204240b7826717b9013e35f86af0012026c00086c10c7202fc7918f311dfe031406980eb1dd63cbc027805901ea3cb4084816309ae05dc38f8056817f002432286bf0d8205bc97b853b0212016405f81231dea135c07e41238996031c0628f651ece306426b8f62817f02fc07e80c51ed103f67778ef101fa571a05fc6bf0012026c35a839509ea3da40628ee901d63bd4069805680b300d42dd85b92889015e02a80b10b6a1304ae28e0b1c26381c32d870725ca2e72004cee101963da40928ee10182000405f81ff00124eac94d8f0d1dd631b4790400983fe049477080c1000202fc004826325363baa004c1ff05fe07540cc80f518320494000805500b2015c05f80b106a24a6c7988f211f363cb41b484d7073a048c409800903ad0d460ff8125000202fc94d8f0c83ff0bfc0cc812500023c940ff92d881eb1ad435f80f509e907fe0ea8075028a5a7c9e08c191ef20d447c185b503fe2cc21a8c0b10b6a38d426094b11e163bf42e08e5685ff049477080cd000202fc797929b1ee9066677080cd03320004797814d01963d9409292d8833302fc0929183033107fe05883791e7d06661ec81251dc2032c0608001017e3bac7918199089a12620ccc04f000207541318f9b1e6e3cb40238f0d07b202fc05883790d6a1afc2da85b71e6a13e426f8e53144e3cac9bc81f9278205248ef41259dc2000409281990b363cca0ccc0cd00023cbc2ce8fc6824b3b8406680010d6a1afc09284f509e6158400894731e5d0496770812503320bfc7e581ff1e250bfe058837905f7191431c842a83ff15ec06580c10002015402c80b10b6a16dc0ff8eeb1e463cb40ea826306d2135c7cd839d1b42394c40583811086143a0ffc59f1fb1066677080cd1f8104962bd8ee10182033402c80b106f2191431c85b70b723064b8883b3084e3c3c7798fbf1f8a11547e184d5024a3c6c9d38f0509825a82092c4d5016216d4077939f16820e0458240fd983203d61e6969e8003016405880c9018629c40008edd1d9207541318ee51da6013c76d83690bbe03d476681991d9e03bc07e8125073a118cb514125809e3b6c26584df09ae3b8c76f858d287503f600080c901ea3b3402c8edd01863b2453882631da60754772804f1db6177c07e80b106d2011c05f8ecb024a135c76f83d926f23b520ccc0b1009e3b6c1b493a72ec23b2c77184df024b5c5444940f5819200045388edd03aa3b940618ec904c63b4c0278edb0bbe03f4023926b01e903f605885b50b6e00e407e8a5c81eb00040648a7101863b241318ed31dba0754772804f1db6177c32386c10b6e3b3c07a8ed706322bdc17d82671db103f62e08ed081eb00040648a7101863b241318ed31dba0754772804f1db6177c05892c51da217042da85b716c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259e2b48e8492cb066c6e042898da60a22404c6671011258eb4b92a692bf195cb0e49578df262520e1c33f038525461a797d08c931914324494d9f6202c2088c0eb0221252e068894a9293102c40a4929826203ac26f890b800e3c0a481d82d0ed70c8c1978a988e4f1b6c3b540fd808e013407e845d0e4e15cc026804707f65d7a393c929008e013407e81d708ba14fc937890b12362404478805f00c61b4439389230f0e23e4290871f2962240c80f93a28e4f4b549ab8727121a19cc49e49439206060249ec6e910b523266b788c92bcd242e023804d01fa241e1f8975e9207017400a8345015d1e1e02f804d0092018c35586b11f01075e31b863b08bd03f649481d71206006c03188f3121603f4478838d08d223e41ccc381241903f60eb890b11e6240c07e89230cb2244c3c3890d120e23ec1cc88f8920f0134025806100c6186cbb247598d561ac427a40fd81fa006c03183f50cd6556a0ebc8f3120e240c3ac81d701fa23c41fa86671c8e5cc449e8471122524f60b4949f02ee23bc9ce91ea920f240c0eb93fb1176493c391891a8eb31d6447788eb01e2246a3acc8f3120603f42a589070aee12bc3ac41d783ae246a49ac2932721075e47986d112061c8c46788611246075c4818723119e218436880fd0de20134024850111f612bc27a86b911d62e9407888ee925f4b2cbbd81c692571994bc6491782761bc207ec57501fa245a48fc05f00ba065a07ec0fd120e23ca48bc57514b628fc4fd8543120f01340238f7c91eb2aa454e8397154123b6243940908ba5da4ae848e7a4e6584c98b42d583360b5245ed6b1032d21fe43f94b116be13f45a3487f965e2cac2808b3690e310bc24095eb0a862d62051c2930446028a407c0d9017a0fc412f4785818637f2003c785101e001a432c07100de186242cc0130c2a4a42415c5531679205606497028f9b0efc1e392088b67194436a85010b651eee36a85012c691af633c8873104e11ac74a44cd88f2501c2a0931d10c61332306c2f91c5a06d4c3b87d925125f6cafd45c3864a2f5225ec0130d7a4dbc99544bb852e5412215ce01222108760189540824352c48e084fd1ab502ee09a81208133087405d809887ef11e42358d3687a30cdc93f425784a2095c0d081ca86a3004c94a94748683441c81c843322090cee0638433016d0cc6a109804859f00841fb93e52d2210aa15cc64b084d0a865ca92bb29b509ee32e835084570fa496094da83ff11e491741d789f61bc20ccc6db0a925962035c2970b6101a699e92c31a7500d61c0803480cf0d3c14392512899019636e8323149d00ee928872c807319dc34a40378cee4baa01ad26727424992015c0411909004e009806b122e00d40158037132203c44db87bb12d6499c19881b5052e325a01bc02b00d600d400989170da200dc01c89851382230443089a10bfe1bba01cc037005600d403589170f76257c93388c3274a2f9c2ff89a0806f00d4035832f122e00ac0358013278e230443086f70da200d42d680390b7a1c1437794390de22eac2f88037271a0a5401d85c30d9a25d44b68bef2a3225bc92e89668077019c03482f4806f019c01b803b00d212f425d82f520f900e69338331052e549a015c01300d6245c01a870d118e1d9446088610fce0cbc33086d1005600e44d0834f2f0650c43ab930d06c20f2409d81ef050a183415088590082016a01cc06900ce0bd4009806b006a088c382872100ca0a1c3a6829322e100d60358013006a00e4601892e8073253401ac199002601ac382872100ce00ec034874d03ae00d4337866913be29841c082f5237100d60eb80130e4201ac382874d0422066448b86d10dee00d401c82552d7e0a0418e81ff14c24f1c46387650eae26820ffc067006e00e401d80690ba652ac2f882f712ee421c3778f852372451c15c827a83af0844009806b122e1b4401a8039007619dc32981d704aa5afc140831d158251ac46188730d2a17c42ff85d3069e266a0ebc01300d6245c33786691d36004c03589dd27f622ec927944d1335066648b806b002600e401d893d141a35fc2f885ff174e2802035c22b06761f34115833b03fe0664035894903ae08ac4a641d780261b449e197b283330cec0cc822b059e0d041e881d712690f4600980f12c4626421a0c1ff002600d401c897312562594108866f04aa01ac4bb828107a2258a167c33b03fe08acbe28337068224d449e82cf12910cee1158199002600d401c803b150a27944ab82112cca19bc12a8a7b05020cec4bf94ab066629b44e683d1869a576219dc3d1002508ae1158a85142a0cec11588150f7625fa40ac01304560f465428a150e42019c01b803b00d20ad417b874d210e46e425f8f8500261b4437b803909821bc4455889d0572450a115c199045601a403383d1056a0bdc0da803922850f461e889e330e225ea356c6dd0d590f4600986d107a25f144af834f2f6625da1e8c01307a2259419b89b301e2262a1e8c3d130e20cf44b143d1802603c41e882cf13210f4600980f112bd0b3e00980f107a20a541a68c33134108ae0ff819913ba08acc388972845707fc533801314021bdc0338037007601a415a962306560bdc4e2833d1ed6466c83d84c1097e31244cd4199923e07fc4838013006a00e411589a5059e25441088b77033219b412a8677063a) (ReplayFast.packedGroup 6 0x1a448e9448581a242a489c916f21ae01040f683c709093c8e87a8691221d3c861b983aa9e3f05940144f1d808a010c8524f1b808600fc8184f19a28607b48e941f183f209040e3834703e20864344830f04fd36de1228de1068e1a240f9821b06a609fa04ac09502d5348e6db8d229e2f04e48e74f15819a030482f4ef39de62ed65da8b5e9df3034477c4f11826e04c48504ed19da2443a787c68930813c167829235077a4862782c3c707724892781cf03019203448014f039ff2033487c4ef19de240dc0608ff89e033c047828f029e0f11e42388b009e0b03340638fe09e073fec060903a9e03032406880c31fc911ce061938881d711ec2398b00816f03ac1e3948a816704cc246407d89f641c477f857b03221ea43bf80b3205201f405b8edb086e3fc2059c0b320553bfe09990689dfb46442c091869df3030c82f4ef5aade55ac8224bb58bee2ed2779cecb0bfe37e2778c0c901863f8a777d0d120da436484e956b2df11a6e0c9819500f11a6634d861d0d313bb632992dc88c7118c24d4eeb850e2ab2774d1a706ba4442772c6191c6e01e21e5c04d079601e2771c3430ea904a637f81290e6a040a76fd22d0b0648e276ec03f20651e0606280cb1fc1045609b8781022903de02080f69d6b4024223904881b7036c75a4edb9fe63fb42cc8fee9db30d748d24095812a09e24b5c96b024d3b5e002827e9dab090cc134ed39da607bc0f391569da745440f4916e9da307a48784ecfab5e02ba4a5c4a112953b362508c029d972ddc23c84711b1d0ba617481350de10bfe19682ff0e1124a621c89289cbb10e472e4ec9a45e409420592129d8f3a7c21b843120b13af67f38433202d3ade343856d07451d9e104832127621d9c4af4d6d987a35b275ac3d309353246253942b19213a762b287469d375ce4bc542cb8caa21cc40d840d05961a4a74ac2111d0b16d4334864c897b1b0425e4e638d0a298a72ec0c11251396e0fc8241052508f611e81a18342071a72ac6450c7e117a729c4d7026a011401680cd27025c94926880b0bee0e7a393c299063e1c9a722c19b29411f460da93d70fa254f250fc5ad036a287a71ac4fd1c8a15249424e2b834e0782714c6390e2d38063908df71c012f7e2348bde9c0338046004df79bee15142a48bf29bef30342a08bfe97b311e45ec4b3f9bee2cfc5b14e25a222473c2c191c89c330fc4341845e9c17218c2c3479d8cf21e72661c08519860e4a703d27d15012e5694288ac890315ec2404a5b972a0e0452d4e018a9e2fd2245c48b091201e26b8c63b0c6e011c0268464967f2cfc5a64d23a2ba48ca5ecc46b17b121d6a82887524c90fde1fb95231ae10fde1fb8d2308e234726fed0db21ce1a44875460d98fa2fc43068d4e9bef37dc5ac8541169537de2a485451679370682f93cf203936de2c0857f2451368631e863726f934de36e82e69a27009401382b2890312042a28b1a8c1f17041e1860e9a0b09c4222864c9a074c74a034d0183360aa419b973299fb0c9c4334ce387ca14c265dc299063e0c0a2e1c2990b8532de94193f09927195423c869a991712841f283812a7a39ac64288770afa20742064c8587024ffca9e4c7fa76621b4aed44078cee0824143834d06421ca452a9599111a101a352c2990d4931b603a94b4875b195423c83ac9893084cb9740d781ae5b623c9c54b0f2530f6314862519c530ce025819f096d300e5f4854528dd0c065f4854506012fbe2a28be90e561cb442a952a891b030424693ce8e5f1b745f488550a8a1bdc25085290c5218b43978e2b11992fa62a288d32a6622b45bb4a55841219dc1438a552fe92f762d682bb056e45642e34371810a0dc452184ee8e8318dc3a04bdb87ca594c9fd4bd581062ce25d2d2772dfd2e7604680ae86670f6c24d41c586665eec10a82a929fa19a40e2918096b706d44c2987706b632ec3ec4a898df231fa542c0e72d0e510c24c4a7b81c21252538c58b0b4529b63b0870a910b00b401983e50caa22145274a67869e4c224c6c98d2ebd298607d981485b70b6c2714a5d806200bc1938d0294b7583c9324a4f89424a72412c2c3278a08d233ec0ef02b1099636f83970cfa15341f484a7104a10ea009c01304c9185e00986169473004c96b42ad80260ab2515c0131a250c460098310870b004c1c24a2780264eda511c013263128660099852942b004c94a4a118026620225bc013096d28360099780940f004cba842178026085a500c0132ead2796009937893c7004c9a449df80265a324eec0132ca9274e0099590939b004ca7849c780264f7a45fc013117d271600993dc9383004c92549b780264c424dac01325e926ce00992e88053004c0144079802601e207bc13501ed26b68ba91730866410a05fc3b7017d26a604b8402934b30f4bc149a18dfe34024a5c57b1f4d05fe390817e917b01144a5414b829622f20a2c14525b1266e3118d0489c31c8427044978db6125a4cbc5451cb5264636b82e893171c0c6494985864a4aaa4bfc733140d1206390848092f7190451147c18e421f024bbc65b1b6d1e5632d879492eb0c9467e43fd8cb6403a088c1310221074e1db81d281330ff404c43d183360f42225c569089525ce373920492df12c47c8496d833652424b5c19b2bbd0b460cd82d085af066c16b42d383360b4a366c19b0d99)) (q (ReplayFast.packedGroup 6 0xe3c337923f0dfe09542e681bf136a56b439a8e4e8057145c00e874b0b1e1c8427d802b1f56463c187807d81062cdc59c8ad50aaa2bb2015c5170b1e00ac03e92f304c2463a03ec5170b1e007419c8109067e4ae401582412dda091c37f82370d1219340948f9d174e16741e785990af61c8427d8fa51cca17e4898823b08ba098c03e423b8e963cf203ecb0b00fa03447bd407d9ea23c64b8c402b8a2e042419f92b906720074038874b0b1e16742cc857b01a600ac03e823b0f9a3e745d386cd06de5bb41e78f1b090a09321b7c6810f624bcc8c796fb04e61182126c24d0d0e378c7a9424dadda0ec4a0685f92e3201060208edc847701f437f86891ef101f619f8de900e218ec325807d2d5e277a03ec01d0a2e16742cc87b72dda192c31d8de90dfe3c6c11d94550f624bcc2f28451049a03a42ce859901a6163c03e857b0e42020cb6b423b8a2e16642ce80d30056007419c87cd0f6e5bb478d83cf1bd2163c2bd823b07f630cc25b83b11da606fc2fc8b0b2e3108ee0698f1b079e025c325863b0f9a15ec37f8403000a08ec7698f6b04d62c2c78e91c684771f342bd86ff000a3b4c7b5826b16163c747b3971882530f54bfb410980ee3e9a015c3d5148651f41c597f722420ce468982110cd21bfc12a8e850b9a1cc4362401d803a02b428b802b07ba147403995170b1e3eac00e823f0dfe093c340864d0286052471b824b0e960c7439097f729521ac435985370212610c4e98083165a2c5c5958b39190e2c0a015c01d015a0074127823f0496091428b8721067e05f411d802b0e6a1b947d28fa11eb63c92015c23b148641cc3a586cd0b1e16742cc86ff0e4213ec1b78739025219347908075025e053c2428f25075e1ec42f284511dea1f040158a02875f1d2c2bd87211f4a3cbc0c887af1e4e0fe491683af117a487a793d59b1e753c962ce85991e353c86839859d0b3215ec28e967528660ed4b578fa5090a0f3c78d8f2f03221eb4792876c86df163c2ce8721231e3e94898836f029e3d6a1b7c51d2d5e3c8211dc6ff0ba60f541c5836f0d123a12038c07100da147200ec5170e9616742cc8f61047600741ee8fae84771b34334923f084a0e242e6851d04aa05247a3401d8a2e1d2c7b086cd0cd2163c3588537033616742cc857b0dfe06040a492b302361474b3a83b507aa5abc2e9823b0482034c7cf87390c9a007422e8f1b1e8a06443d68f2704e63b4c585876c9e4f00cc0168f269f3f163c7274f619f3e1b947d58f609f5f51e428e4fab87ba18647d3c0730a393d8628b8f9f1f421b942ce857b04461c8419f818102924acc28e83d52cf23e948988f6121c65a9c8114fa581063a3a7cfc5170b3a1bfc7cf4fa1829e514cb7e4f9f867e29840c04f9d896a3d3a7cdd16b06b646aa7accf591e353e5e88c92489f2b098413392f319013e4612393ba890b121489c81ed22dd3d667ac91c29e373c6c893446f88de11f458e4f8f8b7219147a94f8d8cd25fea126c24d0476067c4e94e55ad2a39527a0cf41220d3e1e7b291069f0b2b7c2f98adc9bf307cc7154deb847209243264db19bf237ac6fc846b1b613e068d2835d22dd3dee064901a9e2318eca674cb98c6e32e26ddc5ff0bee36ea777d4550bc90f3e7778f1087630f3c1d84f79847652ba7bbcb65226104a60a181289c9f463c3448e4e9e43184c5b28f5a8bcb1bfc97987b11e4217927bac66f08513cf65b28f3d24593dc610097e6801f5bd4007816a9ed71a2413c47b78c761eda765cecb16bd3d9e1e183bd240d3d968d4835923393d667ac916a9ec7441c7b191689eb31a447ac4f6386b646a27a3c181048a060a5e8c6530cae2f42756c6532c822b0273ece7d2bda3ab201fc045008600fc8204f03803e3d1a76cc3dd26851f360178033005a3faa0d1d70f03463b62069cf0301a517e62fc87cd242e0edc9074f61826642d276ec0451db93c46788906e9ebf3c1c5844f5ba2de3d661ad91ae9d570f7430d945100e63aaa7aad5bf30053cee79e8f3a9ea70ebc7334f459e8a04cc854869121693c9e79390009e773cec5b283b120ba48c490b84391e693c0e0678f0281a73c0c06980cb1ff5100e7a784029ea300bc018802d1fd13d3e010982e954b17cc2ff8d0e8567184c5b28aa51e9e48b20d3c1a705653d3e2c092409e9b0f642314c8188ba0f3c79d4b6599022da42fb8b649d570f3c9f747cd87721f322fcc6010c1217e47554f4b85be4552640c5ff19013d1e011816a8ee318f43b84f45826642b27a1c109136514f60bb81730a792a968b5828715493c6e87d8691226102de0208f1a805702dc015907e9e8346741ae91689e7f2a74143916a85ff2c4458685f705fd3cf679a846b06290bfe54d8b1116262adc32b82fe9e771a1c230845d07f20eba78ec0d103221eb43d7876d117a1f32585c0411e390c565888b0d16160c545824f35964e2c845928ab926f62c7a797c0cf01a2462277ac0cf1de93cb68c78f2b8d1250ba29ec53d20dd3bfe06880c320993bbe09b8efe94073bf483b8a031ddd3ca637f8735061a1b12242c1ef03d612148a24f27a02a1a448094f25808a01048604ed98b761b12242c1e32cf63b4a015d1b3215a471c1e181ef005502de7928f111e4603442428177016e1a4476c40b7a15244e48b78041016d3c9683a8691210912167918f11090a) (q (ReplayFast.packedGroup 6 0x10628b859103120c742b28023016a157c7a781c10a7e001437f81c70e7e0424c2b80412a2e02440c48f4f13523a541a340418a2e00140e08071021216440c481c90a2e159401180b50abe3d3cb7d966d000a07040e38071281a01042c898570f9a1cfc0c489a90af61bfc1a380d304c207c47c88fad01d5071e28b859103120704002936d021201c47d581c703930cfc14980d2838f145c01180b50abe3d3cc2b800526da3eac08481c125723b2422a91d2816b145c2c885650046062419e830f06720cd405a813d80e2503205ac59103823c04002936d0af6008cb3684fb05fe44cc8319025245e432c2358133016903ae0758fc681f7030c0648fe681571a243a1402383ca145c2af85650b1a02ac0a4813d0e7a1cfcb848149000a1bfc08480712cea50cc28e81c907aa10940be80ad25c60a4c01186cd16ca298407d82288047199c2e994ed038e008cc0a4229a32e47e48a782292449179606f80ad052517360208f0508423be4b8c413d8a2e02ac0a4858d0b2215940f2813d2b3616e6b868424827b00149b68fab027a05242bd851d07aa1f2c3a186ab2886147e5b2906721d644dc31890ce815700140f285170af616442c685b90aca566c08480ad1bc202ac2af853f0b9a1794b7181432dea0f7428f45e5815a15ecacd81091bc2060c18e80050a3e5c2ca8b83cf111217948e482870d1e2a7c5578aa3151e2a722f2d0fd21b61e14823451f9bfa01f407c81370f0a417c28f90468b9b00140f285170b721594acd8109015a37849b68f2a8b73145c2c881808a3f1a4483344b987ea53120d1c1a320e91216067878085930b240c14421826642da164c181015a0d1a120c63726e5079612081c10a2e16440c1818502920792121c243174d0796002851d07ba034ca2a807102121bfc149868904760dd2075c0eb229a44cc865916103ca04ccb8c4229845223d2138cee922e10906164810904e2052428e807109f600140e085170aca51541ee83d502fa0a4c1208ba7148a0cfc366842088ab2c442fb8b0c88431084b3c8f351d920c52210d53f068d0dd65b29244859309c40a4970903820a8e00280d284e7401c8138691203903e607c907884e309c428b81090b2206047a38de084e3070428b85650b22145c2bd8071021200140c0959b01a60f74772812f2266418c3c290e884b71644ae441c187b216340b5cc6d0a3d03e684d86912125024619f8bd11d9248bc0488b0116262a3c58340d3a45e4654348924481232c5c2358b0280fb4a7c87f401d88aa098c2f74005803a0524164801d02920014343807d01f205d4069967508ba116c04883fb264605aa069c25b0aca1d5200ec01d0b32145a00ec07104b601f41ba80050d0e007437f87551bd204242ce829301a63e7425c80911f4216e439a827304e20a8c4e2848503810a8e1f894091bc63994b7882a32551070625c80911f3a1bfc4e2834714020b542108a191422070433844218d0e392c32481071bc610822dccf9d0d0e463c9bb8e6502d6116c011864b03c25d9a25cc6870dfe59cc23093c9190218ec32286e5138a1214c2040d3803a01c4002837500fa0424149825b0eaa167434386ff0e423e84a8083532646086cbb38e4f0d561b947d581e102ee009c06998570baa3c6c7d28f5a88431bfc36292991f1d01f621084b904b61c8427d807c8973096c3aa4421a64e0dd6002836d8aca145a164c3d90bcd096e3a5851681a7109491f83f107aa258c1b6845a804b0fc43358428800b007427d85171bd204240388005029201e4a2a872101062ccc54f8ba1166d00160388025281a145c002801d0be21d2c3908374800b009412d80050f6251548c783ab096a0d4c7a740059f420094002801d0a2e01c41d88109052616742cc80d2822b199c2e88783047a1082069c1770e961c8478d80831e823e043488b17153e2ce419789ac800b007428b807102120a4c6f4859d0b321c840698189000a4ae40a782c9056a066c03c83d50baa3e9489890970af6020c08a40058a2e167400e807102120a4c0128de904b60012242c19b068d001600287351e5900160c4874b0dfe3cb439c830f068e066c0028094804b145c2ce874b0302060c00e8721004a17c41bac083162e2a7c59c86792c99009628b825b0e9600740388de90b321c8427d84850b6e1ec4a2a918f07560084012802706ea02bc51386cd1e5201f2242c72101062c5c5958b33288e2cda201c287153d025604a8279043212da04ac279012a191cad642c7811602ba15cc63d05710726bc383ae81f703ec16381c90d8a009c25c4005800a38ac16a43af8c721914211436f8f623bbca318770849b1b0435f8f4284775dcc11c8ba7046f04a474241a3a2c60aec89c401d803a145c3a5825b0e4213ec991807c80573c1c7af846b16390076390801d0b6e16d47d581a3003a4a342db8fab005608dc05696ea846f091495b402b803a16dc2da87210056068e7d28fd48057007431f86b504b61d242db85b91cca5e1c32286bf0b6a18e435786ff251a448c19f88bf0346099c945921d084e3f547e0928f1b61007600e817502ee145c6f4801d0b1e1664015866f1eea60cc21283d5046e08ec7d586e5231e091e130897a8477145c2c784fb0b3200746f4802b084a0f5411b82411eea0fcc1c7874b0e425704355950100f908de2128f7507e6) (ReplayFast.packedGroup 6 0x9941598f1b044a07c477e4115a886534c08a42b385663dda11ec3d91dc61d4c37f86e70a42491c0398149029a31b40a797010ada1a1c1f882290eaa0cf41a287153082341432681811cee08f4b4783a92b4617545b281f12325040e0818126859f21c4af584811651029e05382ce81eb0ee407a4385867e0e120e0c28103810ef632a840686eb1544415436f8dce13821b6c323183508de72a8236862b0fe475b42ad92ce0ab2187c3f912dd0bfe36388ae858f4fac24a40f5819a03d2151c70114210a463378a2284fb192c506427388ba090c230804d140d03561a280d484e31abc7144265b03659dc25884f884b7409484c906321962e94449424b885645c2121c45d09ca08de322863f08c108a6389875483e30a1c55391b723a617048a141e590da17120f0ce011bee30520e0c6410c964e42011cdbb004505ae0788cf082134b4c96d803881f33c8c88340e585220a3c03c40c5818e030480c40a381ca05ec7a6408986b2412202cc6510cae2a9a017cf8b2b6d008eb5a8dbe800b0014011802f0a2e0524a1680050046022401781490a3a0f54084947b00b239649a088b30d5659e41ba40898a2e008c002802f029207c4a16407d8e361c7435587408083010490a4071805648ba017d4c9005d01661ee930a805f0704002802300fa031403e8023000a4afc355802f00e2037c0e0947b0112169cbc7805901160b1c76a95c106e901660388023000a01f40e0808900b2169a044c16b03c101f6017807103820014011807d014602242d340a380fa00bc03891230bc9022620c841f2806097413e407d800a008c03881c104b501c60e08005004601f4062802f038201f405183d90046001495f86b50d0e1d1c038947b0dfe01640bb82c701f24ad40448d05268219a47ce969281f31aac002802328f63e347d5837481134afc355868728f61bfc232975d2b6a3b6411b837480b3008c00292bf0d6a1a1c3a3802f038201c437f80f90112016468240f98046001495f81c1030605ac2bd83d90d561a1c017807128f622e4057805904963eac2e8851e8147008c002947b0b4e43cc069407d800a008c01781c128f613ec1d880a31f5603e4233841d015a566c0f2817725c601f49a0890283cb51ecb31824915422aa454e8265154503e6002822881470014011802f038201c405183d90929028e017959b000a008ca3d83b10382169c879802b014603e20f0d47b04e21d1a0e0c0050046053401781c128f604247d5851d1bc20f54121837483933b1c7528e9e838300bc06e91830b36079203ed1f920a6445484590b923ee479c03e80c312510316452851681473c1482f9219218e48cc8c580c5125101c694680e10b4d00be01782a3000a008ca3d81c91f56145c08480710b4e0a4c9a0940304ba19bc459826704fa1aac20b8783080a51ec5b2913720ce409c06180a2805f0a8c002802328f607247d584fb0a2e169c24383b10212169c0c08467005e51ec2bd85a7090e123ca0681c128da50b4097934111661adca408f0303c23b4c888819120a21eb42468273204d0a8e0e4814d2dee16e2017c02f005a3b6a139d5bb237d09c61338c8084b7145c2d3823987b2208211bc2372cf1072611c816b03920014011946d23a909261439194848f5d747b5416b87b205aa11dc2111ed508e600281c90453008c2d3851683930014011947b09f60534b7b81091f561474b3a83d503e239649a0940304ce2914a648f9503923b247638d911b1e34742aa8cbe83e35bdc0f2c005004651ec7d580d283933c14863901d212648649198e5d20bd071e3299747158107062428ef081230f94198407d87860ef490540418872416a011c023008205cc03e804102921474bb68090816b0f64212407d8082008c0a4851d07ba515400285170aca01c4a069675038201f2020c041016a0db4acd40b5800a008c05a83dd04b6010408480712e1605dc0e380ad052609c20e3c0b51f561b94340800526da0424a8b85170aca01c401180410dfe0b1c0e38239048e3a120e3c0b52e16008c020800502ee0f7412d8270827b068432640eb94020b5a05ac041016a04246f085170b1a0a8a05ac0b5015a010205ac0230082022c05a8071015d02d600280410a2e16342b280d30472092405a8eef076102d602080230116001428b855f0b22163452280d31daa1bfc05a873f0476290c83986cd049205dc2b2857b1e0a0014bc4873d004659b437f8261297e03ac78740b58a2e16342b2800526da0ec403ed063248a48bc9108433286a17dc59040418046010428b8565027901060208023000a01f41ee8fab04b64db40c4830f016a3eac37286810b6e1bfc21281c91d56071c2b294628393109433385c91c8e610203ec07d016b163428b407d800a0104202807d016a145c2bd84250aca518c3d88f011e0a2d9491a902720ce03d491240b584b602461ea842480fb010420280232cda00143338517021201c42bd855f0aca16442c6836f031248fcae8842511460f5428e814f01220c3c78181e11e0a04bc780807d22220a4c0c882230f521eac3d7877f270e20446e095071d7a11fa048c7430d563b5c92f407d80fa09cc769802d0b99010601180b50a2e157c2b28f4f2df601044448091038f0f74a2840918046070428b855f0aca02d47a7804111120014b7d84fb0f62615c76483151601)))) (q (q (ReplayFast.packedGroup 6 0x129c67145e7978e2f6460845e5826a42822eac133215d174691d90cb09ae48822e6d191231a15fc87d4407880e480a2e4c873296d16e61fa83fb0921147e542849089f31a2c74a44ed8bee2bda275cedf226111be33a8c7e880f47fc2bf9116844f2cac1138b4687f3077c13c4267a3fe47f42c1911683b708640ed4125824a185c1338407024a1abc31c871f07f1101e09286af0c721c7c203826794720496237826709f204944dd8a530cd613b4b408e751d46388c74b8db9182a0a1c1c084eb1a02054c54083fd10a6206c4cd895689d7305474b8c9b065613aa276ca530cd626ec28f968119fe2d7c8e08a3b033631cc5248e1c824b0494276451f982230045fa8be503c22f1c33b86db181d049622b91e923825f8470a8d451c1231cc253834d024913e64f1846f04ce26ec276d68119fe2d7c8f4819b028235146398e1d10262f92275c1b522f24f448a444e989fa4eba273c4791c69107e283879284cf099c2b98753083d099e133846e89632bbc5a28b05077a2a82133ca530cd619b431e86370dfa33fc3a986b10336422413384b089cb2bb457a838115d113861a68af884cf31b40b381630236099c0c444b18a7614dc1fd8576891f17c4b2644858ca619dc3f4446f8ea221fc91d446395fa0c7c56544618cf6116633087e888ab47b4889857f23e110ae22a842b0afe16049134455a25644bc2be9126887b07b4307442ba456160c91b441fa26648ec2bf924286af55cc1ab90f4883b15cc59f92428833160c8e544078e9e44cc91d857f0ae6490a1fcc3f90e9e2cfc2b991f687f3293457943f39a8211a469643d596fe2bfc6348ae6877f11a421e439d81e2014c71d430d99f631ec6b542fb9a4203c466242d59f36442a167c0b106f202b417d42738a8a09ca164c6d1069a0a6470f86f084e712846b6426781c23b3a132d0c3219e177c853425d8cc2082434e41db83b609e205ac3d50169096e05883c3076e3ef2126c6dd069e0a5c9784243808e013422e42298942331a0eac261035106de48a8ce8826f2d4c2a18b2282531c2c45d931d249e226a082c7fb06c1034e6e48862817f0d3c39740a3919a2fba04ac54516a501ce58784691645000e00180732932034a039c0030c8a18e403980b106f2108c2da85b7012a1d5460593f31de63f1a04ac5b50b6e1d447e381b7181501ce0398003012a5264136409580e6039c1ec80030d6a1afcb4280950ada377c4f295d701620de496286c10c72118c051817702fa0b54b7382c8812b0c740398003012a0f64b4295d7085e0754073846701620de432285b50c720a0410187510cee526409b80593006118c05186a30d2e01840f1817702fa2234126924f1eae02fc2da85b7289a3e1205fc0bf1e6d02561ec96852bae075423385b50b6e1abc14093f327d6080c33b8fdf038e39f2049c09304bd000e0018073068a09b2038c2650851001eb9095a5279d000e0398003000e01c4b808751012a116422980d306723e44b668fa881a709b4039400380e2025427384eb000e5c043a88073059e034c265842f0005025603880072e021d4403982cf01a6433479c400780e60b3c038842f01a6132c04a84eb09ce15b43a8826700075d7c483812920c648bc86591332426488406383bf000e000c3cc96a2812b01cc13380d300e202543a886e70dfe1ce41148073059e096cb398461048636dc530830d020a060204ac073059e0c74265868b04ce59cc230845d19a20f8427690cd20c6432c8999243012a2cbc5a68b612ada1954198425b83361d4439c86ff04e506de5da8479004501c60db80d30eaa01c20dbc07301a6132c0db84af2b9a0fd4743853b0ea213ac2738177281e05d412d41b78eaa01cc16780d30996097429f84eb09d2139c2ba86890e86099c9179063036e432c910846f018e04cc219800312150976a02825c859f053496c42b38d12086c6fc827e84db1854b79935d0a4109961f9987484b7418c910922f0866096a12ec2cf24850916373874481a701cc1ec96852bae0fc406981370a4108f63a993ea83e30974134864c826f374c30a40d380e60f64b42823d2e02119c18e80d30a7e0a0427d81f117022d847198b9481a701cc1ec96852bae49bc11e970101ce119c09b8245063a034a122c263260d04de937970107e201cc18e8cef01a704dc3a88281038e248c06989e523b108f603983d92d0a10bcaeb84050eaa5b0430a8267048a002c773959f1df507c632987091186231443987630d2e161433b8b62826f19dc33a8b74817f000405880331e163ef409b80be834f2d7c0a08d9482bb0d5413a414390160e7205fc045017d04561f88e6682072bc42a18aea81a74f545c04095a19a2c22039c07301a60254bbb40d3820601cc069410380e60f642908095829e4752039c0731dc64d1c2db85b50c262d947c1407380e61c04257926f1dc61d4c373972912ce15a4b79864102ba024c114816302d226840d3809480e752f4039823d02065ddc0a78f390ea65c043aa833d068a3d8c2388a9d15d6580456941039dc64d1c7ac40738ea63b8c11e873b0e7208a43aa871502061bfc1a296f30dce298419e984103022e749a38f39022a0f74bbb80730c3209b479f8471238a45a42a18eeb0d962cb208ac3452de6298419e984103022e7408a81f082071b9c37f8143020507c679c8345268e) (ReplayFast.packedGroup 6 0x15643fa877c8d47014c559467183d234da326c1611e3d18fe19a863e8c8b19149394647aa322c92322c85511a622b231fc19b055210dc4e6849d0f2501161a782970942011463b4639852e287a163c2c716ed17d65748ad100a62c422f0d5ff0821175657e8b7d10ae2ce22ddcd7d18f6342a2dbc375163506862a88b26800300040d0413d800204f211fc001047d037e00080de83e300040f845b58002341229ec001101d14ee000898a8893000422444f580024c12279c0012eb113be000966889830004951400b8002002a21ec00117ed10de000896c811b0004046425f8002097a216c0012b5909ae000826a883700042164417800256ba1fcc00122350f0e000864c878315443c143bfb16a120a186c30d1d190eee0328cdc875f2cec27f8b4a85d32d242a78b56859f1d14166c6d304e1036655f8aa329562d3a049c00101b2024a164c34d15e10b1e66d839d1a9109c633a85e084b70bf45764255968e4b9c592423785fa2cda10ecb1108d62c92101caa10aa62a720e9c31f102505f629d933282f30f8c1df401d8b3200720a7c74b16f503ee04d80fa829b0c8c3f54143863e0b2209ac32114a9023e047841a81ef1a141fc40e98276175206ac4170ce102c636b82e880e70ee472940458c4e30f2019c3bb01ed00761ec82c680271a0c00e401182de14f2004c54d19210006000806300be03542908008800303540048a39272e3f54a278001029a02c41bc863f0c8a16d4290851704aa0f641d78fc10f32253423c84691cf22ddc6f9894b1bc615b4101400981aa00049308fd5078205e40a2827100210006799800101aa01cc00484cb1cd100265e4804d04b60124004804b007a02c40198f131eba3ee47ea813303d20da42ef81430ebd00460588379251e0872000cf330002004406a80b106f216d42db85172de6535426593691faa1c54009807914560f647dc8fc1122a5c5c7898133008a0ebc0744045808a02c47ea83c3006611a420581d31dc2202c3af81ef03da3da4bb98f4881d31e647ea4013829e3dfa008c0b106f205f406a85b70b6a08dc38a969b24c216ec7998fcb0afe3f4c0088fb9008a09542608f09059e1a8c4d9801301d2045c0e6813482fb03542db85b5046e1c54b4d80b10d6a1afc31c8f331f9615fc7e98011059a10dc12a84fd098252c41c08f091cae05f427a443781aa16dc2da82370e2a3ccc7e5857f016210dca5883811d66529451c8e7a886f095411b42cd81aa16dc2da87152d363ccc7e5857f1fa600447dc80450276000405880330bea008c26094b11e1210f47a48271859a3dfa11bd2611fa901cea2c8bc9009a012c02485b71faa3d747dc8a0500e50356323827101aa164c2cc86b50d7e18e41e084ef183213cc0bed78d25650356323817d04e2163c0588379075e16dc2da86af0c2618e438f8fc11fa63f543cc840b1dc2035477b8237086e25342da85b71be237d42fb8df282fb191c35786390e3e02c41bc83af0b6e16d43098fc11faa0f043cc840b02fa3b823ccc5b70b6a008c6de93b31b8517d62da85b71b3113be7e985b70b6a184c7ea8fcb0d6a1afc2778fb909a217d2323cfd90b6e16d43098fd513fe09521e0c5b70b6a184c0588fcb1faa3c2426082558b6a16dc74785b50b6e3a9a10ec6470b6a18e412a935b154d04d61e0813500123f2c7a48fd51e263ee410e87992dc90f061e080b08363555c5dd8c4c826b06c409a49159fa63f042c08f32826b3cc409a8f0c92171a2c4c6490380c6017424d48f5964a23d456941258a2e0492039c5df145100ae039802a91eb2bac0788b28917f15d4a718576917b22f436b86dd16fd22f657186d115cd12e625c845e87830edc1e08fb68bcb17942ea9108917316dc38083fb2a8d00ae0158b5c915f000c00248a595322ac454b80f1155906860d092cd039d228e58a8b1115d203c4568489b96ee2b845bd80f115f1224e36896190de106960d28fd08837106cc1148719e9642c2127c6d10dba21c211fc23f049e1932438c6d91a1d010643880408f9b1f346474871886210dc82b45e5827617920ead77303a921b61a786dd271e388212bd49904ad20fe1e2851084af08543368cb91e2219320fec66f04ad04f6b0581fd0cce04f2415cdab08d23792410c1b50cba08d23c1c783128d204e3688299069a3264ae147e99b92382a3e6cc71188a014c61647b79c2e014c67947af8f622bda3d6c6d100d1079632881e48f5338ec6e58e071d611cd636d87348f27054c5ed47358dba1cd23c2c5ff154d1e0e42a88d31c711e066f3805319a51d3e0a998308e8b20fc4994741ac0a1a5c04d83e112f90806130820125e50fe610c83f8899f0d2c267473985c6330a39ac6d119d505ae0b58e7a899f0a7c26785548e1f1a140ef85ee899f1c3c62584cf0fca26421b9c37313511cc62ff8be68d7b195435e472f8bee3bb2396c4670d311b8e371829f27191c6e1a68f730e591926324910c8e2b3a645af46498c92468a07dc0fb018240fa366cb35153e2ccc55d980d16611b2e59a8aed153e580456a453b93ba14ea362cc6d2bc51b0654c834b152d1a766a585011a85118e231868f86460cb455a40739e0e01ca30bc68f1a46185a347cd23225919c61e997f68c930d748b6463181ce0cca30bd1350afa44a21abc3572201037e06f8deb1739183e2ff95ee8bf3)) (q (ReplayFast.packedGroup 6 0x27bc495892e806f012c0238039006e0a04950893a87b714fc6b788d110e6013402580470ac21a0c2f5845f0be20f6c03589e687b719540e08038872338dc99243338a7e27c45398a750aca29e43688d6f119e2184199932514ed0cce1ed86ee8077010401d839114ea29e4199874d07b700640308a730bfe297c33286c712560f4ebbd86a8866714fc71c88cf10c21b44377403b808214fc48d83d30be238dc02e804d0096011c03080630e9a186c49596812ef6600418e82930d0a17bc367827527220d2410283db13060ccc33f803a87b71bbc45588a924d2493c65d8e3913ad0f4e026804b2ee90f2e5bb806100c617c430d977b3002254c4e58729111a00da1dac92311f2497448043ab952628fc28c8a1c87231c8471b808314110e1e02f805d00c2018c4924333925a0a1c4bc426fa96213f4516424181062872020c047009a1174479804d008e01020fec575260e15ca0c9d3ed0e1102e62bd80b915c62b84a5884a303262b7205cc57b01722be457d94b109462bd40c9c92b2d020bc445791ca817312d42bd840500a6246c5bb84b70696195423c81fd16d20e441c0846f0732227424883db032602e407b41fd92565dec5649607155907e632f88070e0d07de33c94c0808301047be41df83ee1d6ca8c977709664c1c374868310b607e422d81df136d07e635d9519260e1a0cc348c6d07e2199c232826f078507dea8c83dd260e07dc374868310b614542458e4100f1038607080ae833f0504597412182421a720c9c49b06661e120a3d871188104d6c388ac882630d2c1d3412f86964592093d17b22ee15fc87b411f808e01341218e77120503fe2af85390a6e190435b960c81f732ac627938a81eb12841f2945a81bb527cbe383d3015a56fcb42880903f903262a2885311a21e2429440c587e214ea060c6770cae0a1c1048729064204d4446874081330fd46659480811b023404c40b7956a2bec57b8a9917862bd205ac183030e03740cb40a58c262d94275409186962be203ac65f012101ce07f94ac807f1c548dd4027867209041c384f5003e009c056803f26e2062201fc33904820e1c27a82150cde007c013887b037e4c84056818900e201d496c402786724c8410a887b037e02b413e811b2dc201d4b428424803f090400f82150672572c13e866f070e0fe427a93210e0614f4b35887b033e06fc01389e3015a101401f98252566046c0a396e1302a1094c34807500e60eaca7093da80e704bc05b857b04460d4c039859309e20dd481080b5014a4e1c3d581911da23e5a05ac0c9018240f2039c57b0446409407d80a5270e1eac0c89110807f0ce410a887b04820e1c27a966b0cde572c00f93210e0614f40cf802703f2278c056819302da1a6c50a84250b960d4c0ca81930672085443d932103f202b421283cb007e02d41da857b080a09f411196af024e01ccbb58a450eb2165c1ba811f01ea04c48af851f20c20314924902080e700fc2bd874d00e6257c8b040738c9a01cc835495f83d2476a039c64d211e426c817909521263fcc21980728c9b3c5c8128f152491147e0f491d6870f0ce4120932104d259aa1a8c26926410906120827d85620584a1b4241867209f4990866f0e0609040f8925a848302b419c82152b26090413e93210cde1c0c0b28029001607c41c39429084e1acc28f4241867209f4963821510f64c840fc80ad06a2064c1208185070e19324a3c17126450b7e1a4894681eb40d47fa90bf01ea431208fd08d1fe2424407a902c81df03bc16f811e929b2ddc59a8b6716de1f5458748bf964a014c58b489d96e2014c599488b8d0e48042998e608f634fcc2b28791800a16921edd5d707b61e161e687b08edf0f6453746a5ac921c32316c04927a514ae9ab888b0a7e512a06dc40506f25c1420683e108ca036c22d451b917e598a281c323158109ee18f86fb04120a1c13d42ff8fa621cc17f44a9a526548455344a5850e2a6a0f6c17f0255021e36a851b0df2127c97c8835010e14a429382990c5a2272043c49f25f220d42958529094a021c0778bcb2d8501ae0358cc100d62c145878eaf03da60046668cc909fe367a035cb050db62c3c75792d3119e07b425482150f22115c43086db0dee140c24f8bab18b601acc008dbe8a071b6c37b8d9318a6129c03598011b2d12a60f69801160a1b6c5878eaf25a6233c43088d110e612a401b8b110bfe2eac6cb44a997822eac5e741ed961e2ba428181ed1d5e2c1422b892b09521e145e744a98db64b4c46a8765095114161a18b828a072c1436d8eaf25a6233c43088d110e62ba40f6803708ae2f049438bce89530c84afe41ed956e3abc58286db063e0a6464c87f72e7a21843ee86a513b6366c0a186ef03a661dc282850314660d7c15f80cf03da12a43b7494782a63b32494c6d12dbd245625087e98a8a1fa231ac5ad0bfe18d242bc5f71d59149e2a084a70a3613f429384c4905720ac23c84711b11204e3c98b7a901f0d3c54b42ff92be06ac17f471589ae13548de46b58cbe1ad438a81c518a9202e0fa97668feb339471e47eb865a2afc56687998a9e2af23c9cb450a9e2d4a2dbc65f0cb236f2004c39700110dd6ba185b72e860dd42a78b188f07066cbe1475f865e2a521d1c9b7074600a23a2c32d18a91c5632f86591b511afe1a78ad88d6b198432f8bc48d5f) (q (ReplayFast.packedGroup 6 0x24c44ca89a70a021a920a6c00f29f5048e00c9871120503d654380f1135503a602e80631ae219ac24a40c7803201740319871018e5e3200ec06100be018c00c805d092a61c417b866b003a0134025801700361c7cb40838f02361aac30d98250bda602c07a401d8b320072007c0e90246240400c80e9001e16342c9853f02a600f405288fb0ac223cc443885511a6047c0bd400f81d214fc0a9803d0e42017c02e804b00c2018c091800f120215cc0fe890d26ae233442792f9124614b419e878707ca5dac47841238a7e054c01e816911de0d340a6892302464dac46a817baa66246a091d53b292e238c22b88dc81d300f4074811f869e23aa074c03d0e4203a4480816906aa01340238049240642ec8fd905509be10e447d926f11e503a60a9803d01d23ce476688f881d300f400c80e911f618b448d84fb0b3200743688923195e1bc2074c03d092e19dc489401d80ba03f438b8d71003900f601e811f01d2090208fc0e90ea600f2074c1c1007a0064026804901d21d2c2c9859909e2048a074c01900ba018c24c811f0d0e1cec0bd403d807a0e1c0e080e91246244c07481c9032e0d1c00c8467038e012c023823a838f0c7471b8281121a19d40e34197867e01740308293032e29f41248958832f01740308293032e268c4e487c5129d07260e480e91356273c50b8053150d0726be98913000a072419188ee8393013402491e7217247bc26b88fa82f7012c023806104ea09fc10898028247248c48d88eb11f6133c47740e9948a0174030829301d2013402580470aca091a074c01900ba018c24a93eb01d203f602f80630b1a05ea074ce37148a018c02f889501ea222400d838f002e046c07440f5941224fc5098a0f309a264a074c06100be0bdcc0540c79ae21252057c65b01e900f61c38f39003200f40578e6913fa09bc91d40af80ba018c9f98498807b132c01e88f8814b013402485d0807b13f4734923a803300f407e803d070e031c4788019007a031c057891301d2090c052853f06921f1c45640e98032244c8f188f2815f02bc489804720c6013402581c9148a279c32a812305024a84485827514ee27e41a4930908d6234490c887301d24ea2091c677024627e4160888d249e38844d541238486048c052853f147a0d243228a16815f244c02e8015003601840318293015e465414384a512b251241c68ec8818f0064489805d0036018403180c7059e0a4c8ca828704ca39b44ac42cf8032031c202804720c62914ac480ad13f2001c16741c985ea291454940c7803200f44898047009a1c14063890713f6072429f82f5293e0eaa17ac05d00c20a4c124895c859f01340238ebd2039099602e8061084a1dc43e580ad1269031e00c8913018e0174030949f0526065e8ca828711b9031e02680191226011c831857b080a2404917922121de0ee4063847f10521dfc19d41238aba090a052c04d008e048cbaf403d803202940cb89131e7204ac132891f007909962b688f2807b001479c8e37009a012c023861711e6243447d86870ad6117c33a8901007a0f8447888811216214c14085c8832f38dc03080630c32065c17a8913059e158c48d88fb121a17dc13242f5832e244c0268047000a158c0e44265809a012c02492252bba135c13242cf809a011c0e44197832e23ca0e0c3530246368427741978aca090a0bdcf990a39029600c804720c6017c026806105ea0292074c4330bbe456a052d1c9086646fa020cb5f1442270c2678998807b013402384b90ae1006600c83131236248c00c804101d200f4b62805f00ba01840318ee51c6e006c1c59411032e029479c40e980321d4a020c0190ea661c43358019007a38dcb6283d326b2018402f82f700ba005c00d8063023601c41c780ad2696108c14981c11e7255940bd81a322d211c44b4403d80be017400b801b00c2018c52587531c6e3b945398521141e00f4335987107a60bdc08d838f301500f64f0801b00c6283c1c587e32822299201bc88d296d00661998b7707220ccc0208037059e14fc9ab88cf10c20134023803d03ae248cbc68018807b0ccc4f98037008214fc1679357119e218436c86ef006e010419988d70b2e163c2bd805f00c217f42fd82f5009a00f40238049068203a477f97188033176400c806128720f2c53243338722010401b82cf0a7e4d5c467886111a221cc43e86d90b1e0ccc1ed85f70ddd0f6e4fa8a8707b6115c49589532c5a29a21edc5d90032018456483db14d20f2e33283ca87b7013402488a7301a28b44a9875929350cce199891a87a75e3400c806107971b1c1e94333808215842ae8037059e0e4429f935711a221cc33d83331856188432b8651079628bc4a0977b14490f2e9dc890087230b3c38287210e990cce140804d0096011c48542cf859e09043a58922859f00dc02093250aca158c167808314250b3e1678083141d0b3e47d88f300770e5c16740378076010429f804d0096011c0308063066638dc01b89fb151a15742b08e190d0628fc51889ed0bd6186c9fc89b11526600463d89d6806f0104026804b072200dc4fa8a8716ee1a0c33b83cb0bd500de48986d10a7e013402580471ade233c43080371c3227e4335987112d21bbc2f885ff0bda27bc4c786ab2d020c744c040378a7e35bc4688873003201841ed89f913b2195401b85f10bfe) (ReplayFast.packedGroup 6 0x2b841788355058e53447b797ec84cb54641a2895b0d66007c10a83191cc60dcc93c424995c20d3c3c9853f11362d4c00f827d0aa225343bb83a91645091ea66853083bf077c79c40df868a19b437e977b031202b417180de8487339c59d4087905e021a120cb971a9d08ee36895332abe3e8a090c57b0241085e1ca948d08762c0c23380ad2d06624a007ce61001d077e0ef857b068a2cd45a9850f08ae2be410b8b7683bf2cd40ef8b77105a2be210bd4b1158e0c7c5cc41df96ee2cd4291857b03be054c0f2952e83bf2cd42bd81df0a4607960bf875283bf2cd40ef857b29620d14971929317260d4c3d441df8af61c843a98b9305be54ba0a3c0772b7e01c2049c093157504ee2ff81e481832c0c09d81470e421d4c33598712a3a51240ef80c103fb31045248d4683bf1c8409d875316062914a8e9871028e2ebc5c4834d03bd051e3908753028e29145f641478cd654740608d4a82772c0c09d81fd042e051c11d845718820d34108866b2d060d1444f41478cd603040a3423bb0e22e2210bc66b1592352c22b80c117d907f659b81c903bf5edc58181df1962351cbd49683175d077e33580c101e2070cb418cd883930d34576413bb00204ec59b86d10cee007c02c97970bfe2cc209dd801050e04ec00f8bec82770a1c00f8aa70bfe371c1a78b9e81a71b441a6831f0532074c0a197ab1932034c09d87f7115206cc1af86ef019e18148c241c787ca11e416541c3973e03c45f640d385320d3418f8c5d30ed007e069801e838315840cb41bb8cea0c8c39741978752077a0bec29f060505ee28b842a812715ec59b82b501262a7c1958a49050e2cc4363866505e22b54365984d13020cf459987fb22c65dac308835f06ce09b49af8e590692601c2c18f6481272aec178857b0ea61a2453183450cda088c37e92ed15da0c7c0bd83f1015a305c0498eb482f715ec5818479233a124463686c50ede110c885919f0afe468a06ec0dd15762b54178817b0dca4c0c57686cb063e1ed20bdcb37166661342fb8a9f23b60d14949861281bb29ac26486ca801f003c06e401f801e007a013c00f004d0576007863e824b003c1d14123801e049208fc00f02f9039600780e481fb003cbf940eb801e03aa07ac00f0d3503a600784bc81c3003c42c40d3801e0e12063c00f144d02d60078290814b003c1514079801e070a031c00f096d0186007821680bf003c500405d801e278a026c00f138d012e00789c08093003c4db4029801e00a2023c00f00f1010615a803d85e21d548ea401d882e10aa003d025000e418a00dd40708f2213200ccae300362b9456a801d000a2b5c27f803d0e9615943e087b1247a2b7caa685f721924a1c26f8019116100f60078ae315aa007456b801b15ca3ce401e86e500822b4425184cd15ba2b64332856b137e22e418880b880833ce401e86e515c62b5400e8ad700362b9434383f100822a5c02385f10bfe2b74c388c62808f19ac24f86d5250e22c443992eb0c4a189c2778acf2c2a61c455940418dfe002a01ecae315aa007456b84ff0dfe2b7c2fb81bb174222c454b8873075a002c568401d95c62b5400d8ae50d0e1bfc2b6970106de3ce4a58801d15be17dc36981bb174222c454b887d10e619b413883ad072a2b4408a85b51ced00769f98db302fd006e390870500362b5c00e93f280372b8c382872100362b8c32987071182218436a85651e721404378401b80362b7ca3d801d85fa2b5200dc6530e0e23044308932803321f416640178ca228da00ac0d30b09003e00b88fb002a006c01e800f0a7e15842ad88f9120223cc49183e9023e335a007c0470032006c0209063002e15ec007804d009213c42cd90e9226611cc86540158036006400e8015008316642c9862c803b005c47d40158036006400e866b002a1654074401d8036006402680490e2e03f43ac40178032006c052803d002e006c007804125ce2344439867f085e1b6c00c846700ba018c24a89132cc64b3c1da88dd068a0072020c03d002e154c00d80190b36167c0268049247a345c911401791e6006c00c8487016a003c02f80170082031c08d804b1286060a025c01b003235c401e872100ba012c02380610b3e2914a84829302b90106020803d124623e46178900816b006c00c80a58b2616340524015801e006402f8017002a2254522811b01c20602020c01b001e6274479401b81ea00f4390801b05f20d5200dc041002e017c091811b001e006c4dc833d0169006e030805f0082048c17780170236006c031817b30020e3c5db417b81ea00f4390835481eb003c020948711de05ec020800f00be048c00b811b01ea0d1405a40f5807a03c44a9803d0e4200649d883211d424dac339867b11aa4cfc29f80f5167e24f4486417b8082003ca438123007a25844c989892c46269a0a6c66b018103d602e80632cc630dc2494041924600f402088e311d60cb41a7919912250106020801900ba018c3458498808301040a6803d0e42012c0239352808308440a6803d008203d44e74041829a00f4020817b131224c4230899e82f708140a6803d07762334934819712720c8c95e4041829a190c01e804d009624f42f785eb0d6e1b3c2f8804102f6070449c80f112a5070601e834f0c9601340238197119a1cac29f85490a961514bae85351bad065e3b0870c82f7))))) (q (q (q (ReplayFast.packedGroup 6 0x163c2cb97370692256c3558ce105e2034c03880270a1e1bf40b98093050207c4134826101be0dcc2f7824f01521954c058b028127003c67c80472b36034c33683452ef6015404c95090b2e4bbc16c92a1012502660078ce12e6e0d144ad802704fa143c069866d0dfa1ddc1b98e6303e24f2c049c61305e22d947c0910e80ab011c0079737068a256c3558ce105e219b4069977b00e2009c28786fd00d60dd42bc873500aa05bc324865506920a040f8826904c204241b985ef16c90156007802700e201acb9b83450dfa095c1348098808f003c67c973706920d144ad86b30d563384178866d01a65deca848071004e085413e86fd0d16374c02482e3012601ac09687350caa03942cb858f08a6113c387861300aa011c12b828101532d940844047815205cc0ea815103b6011a072c07101a619dc0078cf92e6e0d241a280930e6a4b44467886111a221cc9d2802700d61954bbd8dd304fa0124345895b0d661aac6708215013205bc0ea92ef03560b6413c84510bde2d942e286ed16d10266069973706921cd432a834512b61aacbbd86fd04ae0a0413081090be217a45b24093801e09f46e980490d160d144ad86b319c25cdc10a866d0dfa15843bb826b074211040498257051e039407a85150b45024e054816f03aa168c0ed8515145501c667c800f0cda181ca84405589120f7c2c7845c804705fc5aa400f868a01540c18f390046034c522895b2ef61ac40388093001e026473081452962051c25185ff0de622c443983051601051e2488db123864d1c913414589223b2c588814523d60c7c6bd41458ca20e041cc91eb08de5c14b04831f0f5d02660bf8dad1ace39ec23c831f070247ac98091e4801f0d144ad86b12ef601540c1866d0dfa02b40078c171d26002c0a381cb1e0606140a28186812701c41a2895b0d6201540c180230126003c3e6409383065dec79c80d3156e2b242518ac280e301540c18f390126034a02ac09919f2181c5224023aef607242bd8cf90392008c038805503be034c8f986fd03da002c58f41ed81a647cc6928d8b00a600620efc68914c60f8401181c90af601c4a5884a10a46034c2ff86f311564be4294813b8a7e07b2038c055004608440e4857b01a60d1437e8b03015a5dac60b8e930016564c67c86ab050206ac3448a6307c204ea02ac023039215ec04c80d3068a01c43a981df1c5a09042ff805483bf128c2dd40718392034c23c8405004615ec2918071012605fc9f982f109224722049c09301b901c60e4802301a6133459584cd09462d02011c0232ef62da2011c1c90132034c1a2866d0dfa16f4328802303be06ac16c85c510de217c98e889109b601c46459407075a375471893071c2101c606986510dfa19b41a280990392008c0ef81ab0b8a217c448886f263a16f40388c17162101c606984db05b20d1433686fd05025dcc34a86990c5219cc33a84671102085cbb5800b00e210943558dfb07ae17a210bcd8f1b8a4c1c58241df8422034c1a2866d10f60964129809b05022c441f284790bc2324a011c6510b7a2b2410885f10be6008c0d5825904a6085c04d828107ca11e42088819102e207c40e8837263a1d9444b94070582077c71e8e8f1c22375437283a928d1077e23c87bf015e131c2bf82bb06cd008e2f985f10ca216f42bd81df1916085c16c821d0046305c00582811bf6091ea6d96ab03ed087634294e125e60bc428b86c90ea6473a10bcac9042221ec1298d2b1b9a371434486e50bd20bc466682612f49077e2f88ac91c7a352c7478689063e1b942f482f105b244f209dc1df18c231d433c84710275077e06982170ca217fc2e281df10be0c7c44883051a61085e0698d471ba261dc33c84710a861f7c4138873042e1a643878e8e83bf1944c2841c98132034c1a28f39148a5dec3a580831c5a090471e85ff2249060e3a58a44818321cc40d86550822030434b40f1a82a2112060c09b0502543204cc0c115f602643908cf88133030404c8b55166e2b24078854f0aa214fc0c195891649060e14c834512b60c7c1a684a114661b74355977b199a0c7c5b4838123ca0dc45a340f1869a2b2418f8345148a0a640698677115a1c6c46781530fba0afc08581830316217204cc0c101a61c841a2866d29361aac35886c7148a33e474d809916d22bec56480f10ab658c41b88163166e2b24588821d063e0e048f085990b16046c67640f1853216b45a38b370dee1b6c24f938d119e0952060c0f10182526c35886d101a619dc39083450ca217fc0e48cf903be4c5c1c0917d10be4e944648281112222c429f86ed0a6a14dc0b78f1083bf2914a4d86b10e4233e404c85f483931b44069860f1b6a59f2060c0d30cee0d1433681df165a03c42d686510bfe03040e488d1274a21cc54485c5186200e20e4c1c92cf903c60ef977b1a8e03c466c41df81a60d14336977b03be091cb118af4848f19b41a280d303be5dec56141df8bfe1944368867704224b84ae9979681a7077c5bb8457148a5dec0a782470a1e24444878ac716ce034c57c424984c2094a123cb53068a077c4ad8b7715c229140a7977b0e96092443588cf10c25e0c2f888cd25f20d3c22b86d10d6609bc00f82150632054c12382650a62128471394391c5d09961f08dd31b19091e1a2895b0d66085418c815304ca398c1f0824684df) (ReplayFast.packedGroup 6 0x2861938c970e21016e071819c805b003456685bd0b5a1be40a2860d094200b44f589e917a634bc32e81b505320c94104805b01ea4f5c118823503de027401a80a1021e1de416189750f861f7c3ec8155274a4a243d985c72bf60dec3ae819d05c2038a07ac325053206d4952409d84120c9414c81b50cba1db43bc809d254a08d2071c5dd03b1027601a80a080ff08241928299036a19744ba882502ae028202dc6051b9900d6192807f07de038a016c5bd028a1834250800d159a16b437c83e50cb60e040a3857b029e06d401a82210f2a39ac642886f10ee00b404e853f09f60f2440e883b081a131c074846702b2043408c80f500b62f7442584d30dd620fa08cc46713aa04e4104868d25fd0436301813881eb088443b883b098e0434074865b07ca0e0440e840d094206d464283c90f2a02741fe807f005a21bc73585ad2702016c3cf883101ea120c34881190fa105666118d87053221d20a7c145177a16f43068c2100a62eb20a3c5f1028e30541508be1029e546460e414f8a462ffc6fb84e8828f196c0da8c8b310e35d20a2cb15167600340a28c210bfe307a03ac3810cb60f94196870900ea230c46093a5103620dca9e84132eaa03a40d9807f078e03349cc4145959a00d40da822106560ff43ca887710f2054c04d883b0fc2131cac6810b1a360cf40c3400d801a2c52027c10f1f1100360068acd0b5a1be41f28b3b094222141c0897711ce4c5ca00886f10ee4c7441d8a81098e01fc086804f09fe1344269836b0f660a6414d8a8b1941013e0068b3b12ee239c1f2804f019a11e498b886f263a2a0423581450d5e5aea0a2cb3b159a003452484a111ce50041f2804f08f20f1498b8877107603a423585113116210a096c561038258ea006c00d1c75014601c800f0c1900366e584a1159a16b437c83e50702196c4bb88e7262e5004027886f10ee0f142be931d10762a0426380e900fe04340288a59001a211c3d2941309a64bec0ac4051959a4c5c43b883b098e04344bb886f263a2a0403f8381094203a442f88c111ce50041f2804f0afa119c1e284fb0a7e0334016865b0b5a1be4028812d24ce04e4548800d26fe1e9407a4139829e1682096d31710ee20ec4bb886f263a2a0425080e928020f9402783c5019a00b4b5d877915061db2028cacd262e21dc41d84c7021a25dc437931d150201fc1c084a111ce50041f2804f0afa0f14066802d0cb616b437c8051001a1e9409696bb0ef21df44188483086a10c40ac92ff06d6082c3ae412d8df216b425083e50702196c4bb88e7159a013c98b886f10ee50041e2857d10764c74540807f098e0434028800d0f4a06cc0f1853f0b7a088c0e780f5025a4bfc339914b0e72380a096ca81023308240ac40f5a63a2a041f286f901e90036066802d10221dec241809f086a10c497f836b040e003207ac43502b2082497f40e989420e0426381390985039633c863481c71284104829906121fc442a852e807300e459a40d386562a7a01cc00f0072600459840c98cee0f940e380c8807300e40698bf101c6066c19b976b1b3a38f42ff80e518de4e94458978319bd039601c80d317e2038c19b82a903365dac6ce8e3d2e6a0d240728d010bfe0a1c0d5822f05a20f440b98119187657dc80240e58bfe0a1c328835f0ffa21ccc3297de81c731f45248e3c81a7034c597874b067a52fa069c0390af6034c71e8bf11492328c63e40d3965a2a7c069833d07ca0a1c99198190a7e054c296885310e63a2464940d38d122c0c335833d01d22e8a01cc651166e1b442ff84032c4200e205cc0b7169d025605b80951cdd02de2a28f38810b0214c0e94688153034c05b80e50152038c57880e5025a02e457640e395f6148c57c817f099a350a054c0b7015249bc07a8afa8153039405481030152101407183f701ca21a457d8acf15d62bb4a7383e30cf2333c45882cb15e902a607186e70d122be457d8acf15d602a436b88b11f462bb2096caf9025a2bea069c0d315f904b609685690ad6038c2028491000a039423c8121244d04b605b80f582fe2bb2069c0e301a5039679c80e3816e1d2c390825a81bf038cc0185a8816f039457e8afb01be132c05b88a10a2e3ce4280923a816f22540078afb01be02dc29f944901ea35946a494571af103d6265800501ea13fc4aa40f583fa2eba05bd47b001e512444a80b681cb2bec06f8a3515d9037e07a94050a7e4fcc66a80e501be1014096814725263ce41fb814515da141c65b8cb51aca358436b91dc828f10146c18d691ae60fcc65b8d4c828b359c69f8d4b054235ea096c0e51e722bec57680f527e6335407280df0a0e04b41a18d690b9e3502096c40505e204b4b798a57239211a4575412d85e2141c8e740f581ca037c6ae8d5b1aa6350c28b850701ea0d0c4aa40f5a52635542518d5881cb037cbe98d5d1ab6350cbe98cb30dae22846a884a10df22254444800f1886355431c8bb081bf034cbe98aee81a72bec0cf93fb1182218456794e715d902a632a88730d7a13b49d4409988f20a22049c34d15f501c6109822c808f4ff4261400f8cda5e3400792ed008d0156a81852d07ca2c0a023c00f004e143c1a2866d0dfa33e4a84977b12b65cdc670804700aa02642cb858f00e2095c0c481f125660dcc3ac407199f219b40079509068a5dec02380550132)) (q (ReplayFast.packedGroup 6 0x5cc0ba900b091a022482540338e4206a40108563010615eca96904f2162030c84140219952008498a83530066463c991831d195206a43a58e8100da168c233816f007e38347078e131c2219d442b403f807e46ec85984d1215501b66548005033900ce0d480210aca503c1a982d480630d5cab9835906b6458a010cca903524ed41a987210af642f499382b10b1e164c2b2897f01060604010806d0235008685e810124b6179435c973f05f202f4010807b05aa098cbf38e5b1ee201dc0f196f1035a03bc86a90dd1fee437c84f90e10062033401940efa16246ac33e87a30f421e5c3d580ef03223ffc0669152835b434c8509105223a442426b8d1e83534ed4178419f97862d9a0cec7211a7906261548918830b1c84041874b17aa060e1968aba811f023c11f416f879a56a20afc6892d9905660fb940b09b5055e001851681cb19541f180e481c706d4071414f88f22f7a0a3c2fb1b590496154819b05a226bc0d481650099041e16982d703f65bf2063c6d10942074449b400d8cf20032045c3fb0e02199cb3194812bea23b42438429096a022c083838908360864063408d8d1602340924145ad9a46aa09ecc8327e631aa037c06f101504e64348812823b0ba45c0411995622a8c2a78aa0821f043c5808b0307822c42087d4a51ce104361a381b123e903ee0e18bae81eb1bec37140f18dba393201fc11d007d03a61a786708187030cb7c408d89e60232071c65b1915038632985b6816b02d401340af832e58ea053c3530565028637c8272813f001c5b6409d958e2be4555898516cd021e57980b70a962bc49378aea8103003c54c407f90e246aa03ac0e10c62002cb43405b86d20edc1c1404f8d0e04f2023c18d06c100d61a6820906422942016c8ab010e22a2006c6f90455001e0168007001a19ac59d833d2a3a020c5294007805a2b340038d81001e2ef45248d84805b001c57f800d004e2b3459d8b81008e06d432c832d0e1223043ee88c3274a12842d686f9005a00d45bb402dab1a00b2023cc1f184212842d686f90bfe26945d6879b1a3500d6a898d14805b2eb43988d18800f001c59d800d005a605c5668007130a2ac2016c5bd080a329c60f92ad150629fc32e98830b86082418f8299094216b437c8283050a21d4a82837f06f61f7c3ec809d0fa64a243d9810f10424ec4184807f006a05543bc87c300b61d72003c5bd1676027c32c83230e1222ec944800d015a19bc2028acd0532013c01680470af6562430380a7204a001c0af81af2265011e0078b630ea222dc5948fdb001500b6c3e8330801b2cec0168223001a2b3458a80470102293c04f892700e9027e0078b8081030ce410a800f0702196c1f284a10be216b437c8839106620dc9d2881b2af24c74460953d2a6e18dc54081ab0136054c128943724b60a5435c87b304c217a404085f30dc23452040d3fb1d7d011e58a8acd005a003c0238d87001a274411189d500e9011e016800d159a011c2df80a11176020400795d51b9d020605088bb1066205c00680470b822b340d985bf00620a6401682230b7a0f9408c8139094254dc26380e90986103406682bb079202bc3b493872d76027c04087f2815f003c54840a1801a011c2e08acd035a16fc018802d044616f498e80a107ca02bc50d80e302720c9c08c85ab27ce230c0aa8157095603d2071c0af14362b34006802d008e028494485c1035a16fc0188299044616f42d686f901c603c43d984ab095a149409c83e505320c9c08c83091186083407ac81b0eba10342098779019a027a078ca1b07ca4c74291869f01ea046429788c302aa055c40d840d08260f1c06680fb2d75038e0578a1b159a0034016804701420f9498e85c1035a16fc0188299044616f42d686f90a46129c07a87b30232137429788c30ee605540ab881b0eba10342098779019a5aea057cacd001a00b402380a107ca4c742e081ad0b7e00c414c82230b5a1be4250927315021ecc0aa815701c603c426e84d30ee602bc2618839106e206c460953702320334b5d8a910ee903c60718acd001a00b402380a1263a2a040ab8155053216b437c84a10f6649cc1f285c1035a16fc018822301e202bc26183c7107220dc40d88c12a6e046406696bb152203ee3bc88010eba1dcc21885db073d03c6566800d0532011c2df85c1005a028498e92730b5a1be425087b301c60f9437580f1081a206c46181191d8903c600683c9159a011c0d9803105320be4078810f01d220f441b87e111820afc08c80fa81e315f42888843100615642368a8b2e49038e007802c8143003c2d68d9d094217042df8dcf064e1c24460883709860a6437c84a10f661bac6e64047959a0a6401680e30c46011c0078dcf064e325c3844047821a038c3198623159a0a640168223001a16f402380a10271011e2d686f909420e0464583fd2a7a1e5473587b3008e21dc26986eb103a20ec20680e9019a03c441f41398a4603d2071c0e309422c0c32d8acd0b7a148c07a83270e1223043ee933081c72b3414c85ad0df2043407187b2821b00b456685bd0a4621bc45d810d2a7a03d408cc3270e210436086800f1b9d0436193932c81c72c5400685bd0b5a1be429183e50cb64bfc07180f50702322ca9e87951cd6321443b83c909a6207420680cd0d1a10d41df40f580a238fa071cacd0532) (q (ReplayFast.packedGroup 6 0x354b9a8349018655845b740eb819a0354b9a83491a02054c0cd976b2d02030c7548dbd2612233497c850f1cf22a0471340d581860bc406a40db8a1e00e206acac706564682066c0bd15f2030e2bd80c3069e0a1ca2688d50eca0d9433b88d110e64b3c06886570da20424304860b00ce0c74b4088cf10c25edc4848905122e5c62061c0c3069200840668add14925b34b9a8ab2819b030c01098012d99030e143967d2bb2235456e87652d020c741af40bd804231ec1a68209018619dc143967d2bb2234456e80bd2d01030e0108c7b15c102f632b831d05fd02ce928872a81632d5c0d08b80812f2be40298b3480131b7c004407d8e9a00843aa407380e62d6401e86530e0e23044308ae7117a2ceca188fa300c60eba039c03d0ca61c1c45d924f1ade59f429f83492d9a4cd435f403d807a2dfc0068b7d0ca6025c383403d80de2d7c03e8b2508e219e401e8073001a1d540958b7d2e922ab4059832315f602d439f948480fb00f4039800d0dfe2df40058ae3155a1c3445d928927624ed457d403d801a01bc01e407380de2d7c588800d16fa1d54095853f00e601bc5af8b1108f200343aa812b0ad615a4248800510fe48a2039cb55294a2cda006c00f155a0a1c0068ac9017a01cc0078aad001a2b24195828700de2d7c03e8b1108f20cf48fa808922ea124463686c50ede03342b68126811318549af934d06a64b647c34073801e2ab40068ac9065601bc03e8b1116fe1d4c1de807323e900360078aad00de2d7c03e8b1108f200345bf8677259e0224446400d801e2ab4143806f16be01f458884790caa0d0c59b80b1064208247c980cd1092030c5aa800d1649033643f8517244e4d7c8c640c38d0e003c556820900de2d7c03e8b37162211e432a926f0ada2d545718767276206ac3f7881b12ae036c2eb8b688163132457d407d801e2ab4143866b0dfa01bc03e87530162030c571826d0c2a4b645af842b1eaa0fc429d81f115f60d2c20340c3b0e20a1c0378b5f15920cac8bc88af0b9a052c8b540b1955a0a1c03e9871159202c419580c30e2645e2061c06f30e202c4556828700fa5a74bb5833d15f62b8c178812e81631854556828715924d340589801017b2bec0988ae281632ab4564832b16d24f440da8ae30ece01cc89e407d955a2254a24919515922da49e881b5229901be0588b7d00de2dfc03e8b11001e61c45568ac92f522b8a03ec0b116fa01bc5bf8677001e2ab41de8afb3002143c5aa83e527722d1c03e88d110e64bac72485f10c8e2d9203ec06f00fa2dfa058c0b100de4c92058c0b1159222545be80bd066a390c8fa8b3716aa0cbc556801f2f760fb458840bd80de2dfc33b80b1159222545be8afb08b20c8c55680b3867e47d2058c0b101660cf400791f506562ab2059c0b100de2dfc0498afb28922da4bd1800f155902c65be806f16fe0cb4560809791760226927807da89a2b8a037c09716aa1be4010806f0ac62d1c253807d16fa003c44a8889155a2b245b4832b0b5a06d426c8ae280fb01bc2b28b25012e2d5429f8653016501be04b8b550df20084a3d8b710b5e01f40448b25094e1ec400c806f16fa02c4a9f8c6715f501f604b8b5507d20084a3d8b710cea01f45be86532fa62d1c2a680b398262cda058c17102da47d4191832d15f6062456440978042157ca3d8b7101fe342444584b502c600145a38b25076616941cb921b244604fc26a90c281132c949f98b4680bf017c2af879080fb003c44a8889155a2b2403e8b6904f601ce19e8afa80df4f8c367800f112a22245568ac9194a2da2031c06300be34cc66a889a80c7018c2cf859924de156c25a80730161018e031806f00421d34287835480df3424699835480c7156c044806315ce2dfc63d8d3315fd018e2ad808900c6017c99d9631096a025c0b6806f15c22ddc1a7839d10d246b2044c021048901bea5c82f103f605c4075406380c6156c2d196fd0a2a0b7499d96310c9601ba031cd33195a051202fc55b2c5612bc699933b2f1618ec031805f0b4e00843a6978d05e20d5404496cd2351017e2ad8073267618ec25a963102ce34cc0b68171016616748fa871d08c6017c48c40b3889602f4317874c80c74cec325863b00e6156cb15870100c606542cd844909e1018e99d84450ab601cc257978b01aa1904325863b096a018c699962b0af602c42898599047229ec24a8cbd04f203dc61981a510ca174c4528b651ffa409c83380b3219d02f62ad84b524de12bc9de84f12e8a1682058c55b095e4ef427897450b450226451846b11e901ce2ad962b24de58c403996dd14e24e4a03dc323119501de2f885ff22422b72010c72100421d2c12d872101062b5403b8721010600843a5857b0baa0d2c14f86d70646133c2aa8c4b0fca1fe4455899101620bb41af83612f0607bc06783c92562347c2848a0a80ef1c843a5823680db0aacb5e81bd05a207d43c1403f866a05b40c440218042165c4a3932680671a24964402186a600cc010821b0d124b2413f932303e60ce403698030b4500ce01093b506a61cdc10d92c904fe07cc01990bd007e01dc92d861480ef0ac408d403fa4b637840c040338352442c2b1858f035200cc01f931502a100fe019817302ea00841a987372592185411181a9276a061475a40338ac6163c01081a906a615eca9685e50066) (ReplayFast.packedGroup 6 0xf8c1f383eb06c60a9c15287751029000600080831e720244042889530e22124248802b004a52ec43f9226804b020c012873b0a2e099a012c08302f500060418f39013a0d0c0128b7f00022b32012c085013a0d0c012850f001e020c79c80910a964c6c4669269014e2a5455a8035292e2adc0a9851a814f00c455695fb15f500960418f3916522c940128ab8813b5a04287800f012202140418505013a14fc2bb80a715622bfc5b697ab1599029e287800f01063ce40488085014e00c45928aad036e2bea053ca95156a2ae456480350e462adc466874f29c5027604185052d02143c0078f39010a3b0404e80a7004a2a5455a8ab9006a2ada053cb25155a2c4401a8afa813b2ca45588b6d0c1a2b3452d8b1481230274048808306863ce40068001156a0d2c559409d867a0246048819b2ed6020c282892b0a1e003c042808300561b0404e80a915d1027637d834b04122b8456e8ae315a60394568409181225a0404280831e72143c04096cb15722b0c2b48abd158e16cc564400d801a2dda048c50f2d9a024404183491e7202147608491001e4d94656851708564d9cb958e591e59024619e809106925b340af8d6281230cf4320834901065b343a48a470d6e14dc2dc8171006610ac002808981222b82043c49f01e9021693780810106143c0428f39010e310c6ad8d591a8661c44958b0509463552043c0831e72048455a8afb15f261c449586d509ca377457a40858a1e49bc04280870112020c79c9871001e2aac5588a9b0962139c07b4089810a02040078a94810f003c937808107f615ac7308539152a1b0c0418f39001e573c28b98710686021c215935f0b9a11541ae912a810f0d0c0b68918810b49bc04083fb01060c84042856b26ee3ce428b85390692054ca4b92890fee049c1a1845503160d82042d26f0102020c04280c30a0a2b32042c08101061414563408180fe00c45bb407f8062003203ad6cb0062024c5bf40378cea5d0401b4059a962369a016c541005900ce0418f388063020c0008f3880270cac1438366800301fc0418001002600cc0078a9f14922cc4c0086ca802701d4000807f001e004c04182b5297a055c00294d504da00c4b4081cf0e760164a8b8649010a491c04081970d9902167a0858101f102060ab84670ede491c1448149032e2aa414381a280eb01fc8ea400180fe475403a807f001e004c0418b352962472c5558083056a1bf428b94d50ede491c1ec8c6d0d0e15b41f8819700022dbc30c92cb033d01d603a807f0026020c8ea8b352962472ca5e91c322160b542c0873b23a101d603f800f010601d430a826d25b202048e14075801e0ad403a828101064d7c7aa809d0cd6031203ac0e70dfa020c03a96811cb64b2a040c419221501fe15a82f08027009415a801300fe02040418b3b268e52c48954081856a0094009910b00ff020c0a58083167652f4019d4b1239500960128523129600e401280131296074c57640258026074c012832b006601fc1118083056a2bd40da82f106aa5b3489f910326ce073a03fc08315b500ce04182b50a1e004433286c700721afca5893830209009600981d30102003c0124013801e00cc03f8013153200962878aa312962a7a009c033004a0d340a1857f002501fe0198025010e0cac03f808515d9021e1a683a6810b1b4404196231f4622d43b28757159d01fe36880830a1e00e44a58fa30d7e44ea019c2b5031600940078ab1065600cc363800f01061d4c5bd91f5232a4fac0ab934f26be3892012c00f004a2ac41438b7a8067003c55882b516da2d6c57f850f013e0042012c35b056a020c01280b70afe15240a188930cee01fc008850f006501fec008af88067021c57740258da20d741ad818f010608eca9988cf0fba218437886ef0a1a17c40f78025259606ac15e82c5053a23dc5d4402586b654cc46787dd010608ec1ae800f153e2cc425d8ad48027003c04186d10476034c0594011825603ac0078083002200e455180131cf61b447d188a9249e02e44358cf08027020c008803916aa0cac3688fa311561f6c25d8ad88023020c0088b5f028200e2008c12f00a20d4c04182f1067a003c37e966b11061ccc39b801100621854c0c8ba3043605940b093930d6600a4bb5808926be20ac18a8049078600941318f712fce004c03f912315ba2b8455284ea804b075c1d280a680230cf444187370e66003cb3581cd01060bc40c593671cb260645d1821b006605940b080110d8609dcb95976101ae0094024802924ae02141bb412f825e01466738050825f0cf4991412b82562d3c0978325053233dca8296a5276104be0958b4f2f5629241a58cf48257003c551412795921a8c55d412596ee025c570411b82925db2080caeb117e2b4a06ac4a51799020e04180d505d503de59a8aed077a2a7a075c0eb1acd03be0078ab081d731146b08d651492003c5d940d58106225205ed3091551020e05e808300422cea05ec0bd00df01bc5bb40c3877a053403540bd801e02f4555800f018503361a797b68187030cb4080bd154e17fc368880f2f61030e1a1800f067a02f454a8a992c462a7a05ec0cd067a033406180bd04460084b4080d503363914680976b0c6e18f407580ef2e6a34041a48153027254cc46692f9161e2d1428785f916a503be3748437044a0492075c0eb019a)))) (q (q (ReplayFast.packedGroup 6 0x2eba015c00f00622a5200bc0150046036c01a802b067a001c00780172ed61acc0168007001e203a01ac007001e203c180402b800e003cc38894b179e37fc1804023800e003c0008aa2802f2e6c05f8b84802b03bc003c007001b003c00080390d95001e006801530e2005c04191c10062252c0038011002a020c8e0801730e200c44a580230dae00ac00c8c348057005404191c1002e61c40188ac723e62ae2011c0310106008c45888ab0fa621cc97c883529b601641bc8035005600c4c38866b006e4d2c2338ac715860a1c2ff8698806f00c455c402bb0e26004b4094110bae0c740d580370056309c6354037801e1bf41f8804e806b61c4003c08315b6001a011c023006261c48f98ac6804761c40119375010652c42f88031157a54645628ba1158d008e01898711571005e00a80a130e200040188abe802b020c8e080150022000400b8037167a00d41a19293013a000401140358686000401a806b00021bec104832123ea05fc6d68e7b16ee198c1c0847908de3a0c029879d1bcd014e373856d2a320ea40cb986926a100d6000805704120c84029869f0d4e0c34164816b028e00d4b9e87bd0f02217c9b5931711aa17c498495190f6e3a0a02bcd671a4235846b5841f0fc6267402b8d3480a70d0c000820906423e4c18682c902d6051c01a87810d5a33dc3ea899d29ae1eda01bc015013e005e0008abf000200c45aa4015802a198c0198017014e024405c8037001a026457b805100a6343204cc0832962000404c817f0b9e1f8c38c93f30cca37ca01bc0b9002e02440538033002a198c1f286f900220d0c0598b771cbe356c1438209006d02e600b84c90123005c0418ca3002a00cc00b809107a9029e00a8033002e024404f80a707a902ce000817f00a247d41908d58814f0004006817f010652c438c947b0cca14fc05493af1f9d027e04184c91945024639083011bfe5b3200bc033002a005c048803101c602fc0538adc812300cc00b807f92962b2200bc017006600540088001010601fc7028ac9296205fc2e7813c80ff00c45bb80178066005400b809f00a2003200bc033002a005c03f80759592014623c8001027632da00bc033002a2b340188d19300202e46c24015802e00540088b05156e020c0d3805100b7252c5884051801a020c0d3800100a234bc0bf93f31a5247cc68e40518686000419091f502fe2c5200bc015002e2ada016cdd91d99005e6808083034e4ed42508153067a086c88f834918062c5200ac03116210046040802d00222b22003c007193d004601980150022014427e802d002e1504007834300b601d444a8b7700362f3c8f6923706421cecb9a8d2a803713f42a0801a80eb132c041851680b700b400a8b7e80a300cc00a801700a2132c041887e80a300445819407263a218c0088b030a82161423c8b34805b005c0198015002200b4587940710a220dc4208861166a1b54a738526805b140400884cb099a2c0c00080830a2e079491d40178066005400884a70a821be4265800f010619acc3880170d8e512402881350daa14043a9800500b61a043728c630be22aec94392371f920774454969d105e47fc16d802c80b761c456298710a02003c8e64017b0e22b0cc38866b080a00cc00a8011094e15040078051026a1b5428087bb0b66377445888ab11520de44398835105e55f427183b706d2005c1cd880d0f1620140888d1100b5005e00b8ba108ce4d2c5c34051b0e22b1a008c00f000202cc028866b30e200446448b8d026a323414386d50a021eec2d985ff1bba22c4632837910e61cb49a54011b0e20042028c0510166003c00080751cf630246d68b7708f22cb4a0c945d107218a443992ce80eb020c3a9800100e9014602880910996000444a8ac9191a0bc42808005239d0246059809080a302cc0008daf00a202cc0008e7f001e30341a18b2d1c363a2c27e94190702321423c883923ea206c117840e816702cc05040b98642082414393630ece1fbc0d58873259617c464940b3a892000403a800116b101d60bf8b2c80d702a469040158066005403a806b014300045aa406b8d8e01ac05093ea80d7132c03580a781922dda03ac033002a029c265807500d61c8404186c7047901d62a487210166036c05c84a727ce215403a8be8817302cc0008b2c816700c400080c709ce3232053c0150cca1c64050c721013b020c3a94015802a020c0cd8721068633fa00ac015159200cc2a485012cc200cc00a809d1592140436d85490142597c39540a1869a309204ecac90a021b6c39084cb01060cf406d849f0246062c3f48001157d0076238843f08760564b91401580661b6c2a486f7001e000400a801d063e0a641a6973d0e5623349348ce9154e16c42538b2c810b11f43008692803b00cc00a8001007200c46a540158db6152439084cb0002020c37e84fd093e0214035866b0122245400a8dc90316119c419941706f21dc4212934b0f9615bc28b801c81230ad4008c0010021021624f84fd056a1b6c2a4800f000200441f280a1275e24549d182291482303c00a8dc9154e0d6c204840b056e18ac27b402b987e00c469f40258bce053c5df8471179900060418f3901220214040800f0a1e000455c88e111be2a5455a8ac704120c8437d867908e20a1c9678657111e226493487cf05e61d94a4b83032fea) (ReplayFast.packedGroup 6 0x1a4196801f0d6a0154390873506ea53ca03bc65f25fa2f6ca8f930f093a1e64562812d15710156061805501022cea02ac07100c2030c5ac8069003e01fcbdd81c502a600fc0708707118222ec430931d00aa14fc2d284fb0f5201dc3fa8dcc80ef50c403b86f280ff0cb47024069865a01c4050807f0166031c5648c5718aa317c368806918b1031e030831d065e01c4050807f0166031c13e806b05525eec0e28f39001a475420e806d2146608401f802907260c3c24d85752199031e5e28bc7179e2f4c4a58b0281670cbc03880c700c202cc03f95430692032479c89971561032632f8b591802302436887c92a3e4c4c6578bd703c2496460240c7818e018403880a100fe01ac05991d5038a0cb41978b2d21460e4ca0e80d8818f018403f80b31e7201ac05091d500d65eeca428349132e054c67290a33042126c0ff8e3a8167355c03fc32d065e01fc54a8f3900c202cc03f80b500e20cbc55193fb02ba22ec6818aa0816701fc050832f153501fe0508061065a0c7410a80b3018e0c5c0a98ab700c202d403f853f065a01c49fd88bb263a4d8455f40c786a60182050c061018e028403080c7276a01c41978aa31e7203241978ab10a8a252c3d68bea81930cbc55640c780c20cb4197802715290286050948481870cb419780b3152a02cc030802700e20cb455f818300c20cb418e8ab719ca054cc0c40b3a76a0182056c34f1565024e196875e80e3018418e805c80c301840378071187101e60498d8480e35b34030c06106462be2030c323065e2a6406384670d1e1bfc191831d01862ba4030866f015a032c6a38071165e11c469880b30d0e0322038c66f015a01c437f819b004601e40108b9101a5032e347831d0646030c574866f015a01c406384670dfe066c065802300f200841b780d381fa001408b85a1030e1cf421640cb8646030c57480ad0cde1a3c03080c708ce1bfc18e8f3908e234ec460883701961a1c1f8932906f259dca0b811508be15b412f80b31aa9032e69d88bb263a527c056866f00c234e469a81030166494c14083e10c52109c96f96770be217cc3d740c987e24ca412f8f6c818f1dac19180c315d20c74063866f0dfe13041088c170d12002c1e183e11a760a0432988c3117621cc98e86970d3219d433c85f115ee34d497986e524a609847eb40c786462bb2061c323015102fe32a8476810f16b4043407b899e01ea05dc02101fd02ce056931f06160ae40d583791d7501ee03d855481631b5c4c882e706c207a40c78c9c80f71b5c191834b053e312c3e2807b0fca1fe44c882e706c20d7c07980bb031e079c2f140ab964a01645698b19099e2baa044cae1004a2cd45a280891685024602791f300a100ee037802326da1d0c373809110fe049400882270202511c01e4023804202ac059940326da25cc058802300220404092803b0079008e0118b2a817302d40109302816b0d4c059c091016200842bd86e70d722e8c85e9315016602d40bb817102ea0f3c8289111091a404205ad72b281e092a048c353016a0244a0140b58e6602d419a82ea816b1ae45d140b38d724e1417840b180423a72034c54500d1029e92e8b0281430d4405a409f852e0afa04ec1eb005d000600080b08133000408e40418002010204bc0010ba9024600087548107000417e40818002357a03fc00112e101f6000892080eb000448e406f800201f2035c0010ea1016e0008b4880b30004593405780022b92029c00116f901460008b56809f000459c404b80022bf201cc00116e500de0008aca806b0004589403380022aba018c00116d500be0659398805b012c10f811f06360ffc20082b1005100960008b78802f1b9c01085631165002603780212fa600040048b35167200840028b2b0d122b54267801715d900260048023004900ae01097d2804b0084be99341044d008e000857b0a7e157c2b18bfd167a2d1428c8b488013000401084cb00122de400286890baa005e1a9953f26824b242b28016801300242b2802480130084a3d86d509fe465437f80091a0e0a1c329802f1552592c562868927362d92004c02128f613fc0048b53005600840118b22805700844454009804251ec5b784ff00122c8c3a38ae106a6025a012c4ff099600848ca853f0abe009439f873d247600145918b530ffe008a012c4ff004248ec2c890648047132c91d800507623ae45b74017aec25cac2d4401580020432008caf7113a2b7a007c00116ae2d64578886715b100360b29436800f2e04000c001000e003cc38802b1559000600b8007001e00040118bcc8003005c008801500024fcc5bb817f0019008e0418f39001a005c003800f0002020c6038b77004a04dc65b40178102005c00a8007001e00040418b8d171e2e2401180751709008e0038017005604d200bc007001e2a7c00b8015000e003c556800102fd005e00a801127e6066c003800f000261c41a18719095218dc32793390a7e00cc00b802309461efc604402381ba005200bc007001e00045818bc501aa091c5df4011802a001c008800f0002020c5f98bf517f2005c5c59871160a2f8c0288bfa802f0044003800f00622fea00ac0831e72005c17c8015000e003c07d8023002a005c1a68be910aa1514250830117de14a4466863324d232ec03f987100b5005e0118015000e003c00b8bb91296)) (q (ReplayFast.packedGroup 6 0xa4a024c7eb013100e603791f4804b2cd401282f902490096012800d15f2012c01c403b893e591a01cc0250e1622ec026803b0af600e4024404d90d2009438588bb009301245bd404b816a01bc9814049a49e21ac570403b9e7200ec01080492fa62d12024c03b01722be4012800d0996022201dc025001a2dec007870b168a22ec61786db249e4a245a992e7003e02946d1989d0c9e2be42708153060e3b0a01cc09516f5001e00d8006805300a4019402d8652097200dc025005a00d43448097016a02e41a980391e7200ec4df805b00a2006c027402d809200b402d809700731a241a996e7007500b601c8051098200cc79c804f09fa00b4029403980a63ce402784fd0a46009437f8091003e002c019802d809e00943908ba1010600e4016936c8093008c016c02d06a6012a016c2f9012d007e02c801f1e722c8c58b8d3b1182218459294e715a500ae344803a803f0164569801f15d600ac0328b288057007c01089f70155007e5698059001a2c8c56088bb249e513405c8b28801f003c031802d003e01240158b168093003c031802d003e0034385812911762b4c98e924f12a20d3c12686dd25a22bac55c86291bda601200fc00d0d7e2b6458d86dd0cfe03c4433946b1546007c578402d801e018c0068049005a45fc030402d8092003c006802d009a2b548bf8a66809b1b642d7800d0e421bdc250870b1186230445d887d271a4c7492782952612299c1a496cd0d16086c18d815319ca14bc56883e1090e03142958ae10cce3e12024c00f0ac20ea40cb80af09e212cca56806f0b4900b60068adf069e1b74b6f8b6e80570034094401f8cbe007c583400f9e72015402688bb249e4c74007848110d6187c56a400f9e72015402688bb249e4c74007800d0e4201ac8fa8339005a01a42a2804926ae21ac56f802b15c2123ca8c40698d7e2b64b2e8b5280c32d445338ad880ab3ce4007804d1176493c02a926d29f601841a78ddb00822ae2030c8bb249e2b4c3918ae280ab05a4007404d801a1c2a007c00f009a2332007cf39001a015439096cd17de003a02acf39095e01541a6806115d6159c9fa40618e421c8c03c4055801a4c246ed805515d6219c5694055895e159c05783bb15bd01360068a6c8093003453680a2805718a4392925315a900a654f8aad00522a8400686d509fe3e2c38540298052194c5554029805a2ac4014802b1e7100a654f802d156200a445b8a9d00de4fca016c00d009a2a6c32f802d15464bf454e870900aa22ec554924f101e4c22016c02d0e4201240318f38809b00b4006804d153a49bc55180610a7e02dc9fb88ed15520e540348aa7278e230c43e8e73155901a6016804d153a49bc5518061016e4fdc554867b0db2199c8d880c515310186016804d153a49bc551805515521b64a418a9e80ab00b4a8c85f1155635fc556404d805a003402a8f392c56013202ac721001a0124026c129154500b6550802d009a2a8a016c05515361c840248f39005a2a547218a9900c214fc1018c370116054c1b68aa680c300b454a8e4315320d345509337119a1d842818aaa805b1c840248f3915421c9c54c81691b4600b454f8a9d069219fc55684ff112501565508a9f0db61c840068c2f0e222a8c74888bb00922a749448f391b46157454c8c37069a46c40a98306809b30bc54f404995622a5c4078049152a2a7c67e8a99052e1b74006870b1186230445d88c71b4a206c3ee924f0eca127404f886b1c4253d4a4e84bf0b021874314840d153501265588a971c86019454c402980522a8a01fc06f002900a60268a97007e00a400688d911b62a64360829f009212bca408a9b0cbe1c4446188c11176231c40d87dd25121d94c47817d02a60834156926d152a2a7c54e958d30c607e41be9281013a0d7a026c56900932a5c01f8a991542510454f403f816a1a24a8083530ad600ea014c6891e72155c2af802101762e440a98533152e52040148b05179e133c5744029952e003432f80a9265e623a006c32f00e20034551806100520034034832f01722ac2014c00d065e00a401f925d009100fe3688aac8053018401481610e4200340348071065a0cbc18e803f009a2a541548a97101e259443580bd0a7e04641d481c109e101360148153119a311c024c00d065e2a7a01fc00d065e2a72014c00d00c253ec049400d80aa0cb40068ac90da201240308029286e496c14a834925e230a47288c7880530cb40068ac9009201540348061003e054c0568077156d0036026804900aa1c84030827d00d2007c18e82a92f7652140e2806d007e00340a983490d1600a445e94dd00fe14fc040404d809201540348061003e0134bdd8153021e15445808ce5162d0136024805500d2018400f832d1592013436880a718a10136196804900aa4bf455c404980aa0184034801f00e20cb40268c2d0e8a0124632867f0f8e3882024c05500e20cb40268c2d069e2b24030831d00923224bdb8c8c809309f438180a1009213e2050c669042a0abcb3581bf04923122026c32d00e201a4030801f0d6a015413e831d05525eeca4281c500da00fc006834900520134345807f0e6a349c040c06f0b4a169c08d810680ff158439c830e809b0184a42834900e201a4154800d063a01b4196801f0d6a015403f804d086e1ba49878b5080ff0184a42834900e2) (q (ReplayFast.packedGroup 5 0x10c172401989822adc00b843d003e11a40608024802f18ec3348c9515862aec0438abc801300040068011000a312c3fc834b0012000400680050e1622ec9449363041a18cc3118205053e0d2c3f68c4b11561fe43f2801b000e005c63381550032007446f88e1000200345648361031a5e0c30480b0803b01ec56440198af6010200bc001001a1c2c46087dd1186206c0148abf11fa23fca7a8047013e56341af80cf01da06ac0f582812b3a056c28587a3160e1db423a841080130d7c14080091e710046008800580360004559800515ce1c9c0078ad6800b009417c800515ae005c79c801b15660a6447280070052000400686532b6e006446188bb118e007c015881b104e21cc94487650cf20d2426d81f728c232ec0f7828b0c660834023801d0a862b642608ad10002194c79c88e511d22b5494080bf005d001600d8ab30002132c01295b700322304430802b0d120d2400280271e7100160008653001a0a64a3081532b6e231c3b288c10fba001437f8007005215ec010836106be0afc8fa818b019e042c076805503025b5c0478944804f4954571401b800200340038029067e00e2008c001001a219c63d8b7e800f006c00080070f8a2b52003c0310002001c3e280270d122b8c0008f39001a1c2c4608861056a52c400886a11f450046000800d0e16230441b84c509860be437a8d77005a1b94008402d801a1c2c462876311861f4c1048661005a37bc1a487490a7e064c2c3835b277e08cc3c7877b129100c600087c505f21a9c250849f1bde2b6456b815f0692291a013c22305f200fa003c0250036008c010822305f200041439195002e00140268201000e004200dc001004a121417c83d4800f06ec01e4001804a001c02b8001006203340294001812e015c003834f0dba01f403a80010066009433b92d3050e5ea432b88d111aa00dc08488730eca0aa496783c700a601bc033860b232a0d9418e861518760344a478e4312d610840a9804f00a23b34b8c4001804a017c04b81c500ae001c1a786dd0cee4b4c46888d3103621cc3b18061004e028401a865500023ce4a5b847905020d749ec809b137a01440b48589302100060e28027006a195413e801b000e1b741a792d311aa1d94468881b006e0a5c33b886d0cd21c0c03e80750af6017402883e500c60d9414093d90136013c02284110a7e012400084670119018e32a86dd069e4b4c46787e711a221cc33b835d02661a5c08483c708f603a4b8c4061800e015c36e834f25a6233c3ee8097038a00dc14b867700be19a4ad982812f6a06ac15e405f8672025a02dc54500e501660fb801e80ab008402f404d81be) (ReplayFast.packedGroup 4 0x4a0014001804b048619dc0008653000a003401e89290da25e441a7800715660004329803d0e0e231c3b288c110c214fc006806f23ea000c37884fb0b4a062c00983390051001e000800d0ca619dc01e97910006012c02d8f38800700043298003001a002479c800b15fe19dc0cc8006801701bc0018acf000a000400680150dfe002479c8003156a56dc46087dd118621cc329958d015206ac1088ae90a16002c1408058801300040028003156a56dc46387651176493c46087dd001a2b3cac6944d03562bfc054802100462ba400a83490422261c1af40058006001457d8003000a002457f8001004a194c383806f1182218456797832f3a24cc2f88af515ee44849b6844d005100260008025000a000c006872115f65b344944007801e2bba002c001001a0cd401c4003800e00a4000800d003600141a5829f1896208c008870b082a1fb446188c11176054c40d87dd25124d8c10286230c5618cc004852301763ce40138017098210f455b801f2502111c0bc93cd072a151c55e820f0032000c00e4027801a4a249b1820b041a18ac3118c4b111e1fe43f2829f06961bd4a7a8047013e563452e835f019e03b40f5815b0f461e9c3d2878d0f721f5c08981b9051a00ec04295a1268a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35806 : (runProg 6 (evenMask 217) (s35806,get4 s35806 0) p35806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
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
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h28 h32 h46 h58 h64 h78 h79 h87 h91 h96 h106 h110 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35806 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z6821,(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R Z4566 u106 106),(R Z7790 u64 64),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z5165,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,(R Z5748 u120 120),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z181 1),Z3800,(R Z7123 u28 28),(R u1 Z181 1)⟩,⟨Z1182,(R Z4718 u120 120),Z1182,Z1182⟩,⟨Z2053,Z5383,Z2053,Z2053⟩,⟨(R u117 Z2843 117),(R Z5828 u120 120),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4092 u15 15) u79 79),(R Z7434 u28 28),(R u65 Z427 65)⟩,⟨Z1464,(R (R Z4991 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2248,(R Z5492 u91 91),Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6114,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4310,(R (R Z7656 u46 46) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1729,(R (R Z5056 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2463,(R Z5583 u120 120),Z2463,Z2463⟩,⟨Z3384,(R (R (R Z6519 u28 28) u46 46) u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z6878 u46 46) u110 110),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z4596,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u117 Z1069 117)⟩,⟨Z1969,(R Z5191 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2724 53),(R Z5772 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3839,(R Z7191 u28 28),(R Z250 u14 14)⟩,⟨(R u57 Z1250 57),(R (R Z4912 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),(R Z5408 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),(R Z5848 u120 120),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4115 u15 15) u79 79),Z7472,(R Z515 u15 15)⟩,⟨(R u32 Z1502 32),(R (R Z5007 u15 15) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5524,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3211,Z6298,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4354 u91 91) u120 120),(R (R (R Z7693 u28 28) u46 46) u110 110),(R u65 Z843 65)⟩,⟨Z1796,(R Z5093 u91 91),Z1796,Z1796⟩,⟨(R Z2501 u110 110),Z5675,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3443,Z6582,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,Z6964,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,Z4649,(R (R Z7849 u46 46) u110 110),Z1113⟩,⟨Z2004,(R Z5330 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2744 117),Z5790,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,Z7276,(R u4 Z335 4)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4945 u15 15) u79 79),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2151,(R (R Z5444 u91 91) u106 106),Z2151,Z2151⟩,⟨(R u121 Z2943 121),(R (R Z5870 u120 120) u124 124),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4156,(R Z7514 u28 28),(R u68 Z580 68)⟩,⟨Z1544,(R (R Z5023 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2402,Z5540,Z2402,Z2402⟩,⟨Z3258,Z6362,Z3258,Z3258⟩⟩,⟨⟨Z899,Z4394,(R Z7718 u28 28),Z899⟩,⟨(R u4 Z1833 4),(R Z5128 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,Z5697,Z2576,Z2576⟩,⟨Z3498,(R (R Z6658 u46 46) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3757,(R (R Z7031 u46 46) u110 110),(R u68 Z162 68)⟩,⟨(R u87 Z1160 87),(R Z4678 u120 120),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2027,(R Z5363 u106 106),Z2027,Z2027⟩,⟨(R u53 Z2762 53),Z5809,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4059 u15 15) u79 79),(R Z7348 u28 28),(R u68 Z373 68)⟩,⟨Z1359,(R (R (R (R Z4962 u15 15) u79 79) u91 91) u120 120),Z1359,Z1359⟩,⟨Z2210,(R Z5473 u91 91),Z2210,Z2210⟩,⟨(R u57 Z3014 57),(R (R Z6014 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4256 u91 91),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z5040 u15 15) u79 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2432,Z5560,Z2432,Z2432⟩,⟨Z3331,Z6442,Z3331,Z3331⟩⟩,⟨⟨(R Z967 u91 91),(R Z4500 u120 120),Z7742,(R Z967 u91 91)⟩,⟨Z1871,Z5147,Z1871,Z1871⟩,⟨Z2634,Z5724,Z2634,Z2634⟩,⟨Z3570,Z6716,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z6829 u28 28),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z4572 u106 106),Z7801,(R u53 Z1032 53)⟩,⟨Z1936,(R Z5169 u124 124),Z1936,Z1936⟩,⟨Z2683,(R Z5754 u106 106),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z202 65),Z3808,(R (R Z7133 u46 46) u110 110),(R u65 Z202 65)⟩,⟨(R u32 Z1200 32),(R Z4726 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2061,Z5391,Z2061,Z2061⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z5833 u120 120),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z436,(R (R Z4099 u15 15) u79 79),(R Z7439 u28 28),Z436⟩,⟨Z1472,(R (R Z4995 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2256,(R (R Z5496 u91 91) u124 124),Z2256,Z2256⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R Z6154 u46 46) u110 110),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4316 u91 91),Z7676,(R (R u78 Z704 78) u110 110)⟩,⟨Z1750,(R Z5078 u106 106),Z1750,Z1750⟩,⟨(R (R Z2478 u46 46) u64 64),Z5655,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3412,(R (R Z6531 u28 28) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R Z6890 u28 28),(R u65 Z34 65)⟩,⟨Z1087,Z4604,(R Z7836 u64 64),Z1087⟩,⟨(R Z1974 u110 110),(R (R Z5317 u91 91) u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2728 53),(R (R Z5776 u106 106) u124 124),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3858,(R Z7227 u28 28),(R u78 Z268 78)⟩,⟨(R u121 Z1268 121),(R (R Z4916 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),(R Z5416 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z5853 u120 120),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4120 u15 15) u79 79),(R Z7478 u64 64),(R Z543 u91 91)⟩,⟨Z1509,(R (R Z5011 u15 15) u79 79),Z1509,Z1509⟩,⟨(R Z2316 u46 46),(R Z5528 u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3233 u64 64),Z6314,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,(R Z4362 u91 91),(R Z7699 u28 28),Z859⟩,⟨Z1808,(R (R Z5099 u91 91) u124 124),Z1808,Z1808⟩,⟨(R Z2506 u110 110),Z5681,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3469,(R Z6600 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3730,(R Z6982 u28 28),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R Z4658 u120 120),Z1118,Z1118⟩,⟨Z2009,Z5335,Z2009,Z2009⟩,⟨(R u117 Z2749 117),Z5794,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,(R Z7286 u64 64),(R u4 Z345 4)⟩,⟨Z1325,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1325,Z1325⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5448 u91 91),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2979 121),Z5954,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4166,(R (R Z7527 u46 46) u110 110),(R u68 Z587 68)⟩,⟨Z1553,(R (R Z5027 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2407,(R (R Z5547 u106 106) u120 120),Z2407,Z2407⟩,⟨Z3263,(R (R Z6386 u46 46) u110 110),Z3263,Z3263⟩⟩,⟨⟨Z913,(R Z4408 u120 120),(R (R Z7722 u28 28) u64 64),Z913⟩,⟨(R u4 Z1838 4),Z5132,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2600,(R (R Z5702 u120 120) u124 124),Z2600,Z2600⟩,⟨Z3517,(R (R Z6673 u46 46) u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3761,(R Z7042 u28 28),(R u68 Z166 68)⟩,⟨(R u87 Z1164 87),(R Z4684 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2032,Z5367,Z2032,Z2032⟩,⟨(R u117 Z2786 117),(R Z5815 u124 124),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z387,(R (R (R Z4063 u15 15) u79 79) u91 91),(R (R (R Z7394 u46 46) u64 64) u110 110),Z387⟩,⟨(R Z1364 u28 28),(R (R Z4967 u15 15) u79 79),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2221,(R (R Z5477 u91 91) u120 120),Z2221,Z2221⟩,⟨(R u121 Z3039 121),Z6030,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4272,(R Z7637 u28 28),(R u78 Z635 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z5564,Z2439,Z2439⟩,⟨Z3351,(R (R Z6478 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z980 4),Z4509,Z7754,(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R Z5152 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2661,Z5730,Z2661,Z2661⟩,⟨Z3589,Z6734,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z6838 u28 28) u64 64),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4578 u106 106) u124 124),(R Z7807 u64 64),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1948 u46 46),(R Z5174 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2696,(R (R Z5758 u106 106) u124 124),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z212 65),Z3828,Z7160,(R u65 Z212 65)⟩,⟨(R u87 Z1211 87),Z4731,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2077 u120 120),Z5395,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2878,Z5838,Z2878,Z2878⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4107 u15 15) u79 79) u120 120),(R (R Z7443 u28 28) u64 64),(R Z461 u14 14)⟩,⟨Z1487,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1487,Z1487⟩,⟨Z2267,(R (R (R Z5503 u91 91) u120 120) u124 124),Z2267,Z2267⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z6214,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4330 u91 91) u106 106),(R (R Z7682 u46 46) u110 110),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1763 u106 106),Z5082,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2487,Z5661,Z2487,Z2487⟩,⟨Z3420,Z6549,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3696,Z6904,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z4620,Z7840,Z1098⟩,⟨Z1982,(R Z5321 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2734 53),(R (R Z5780 u106 106) u124 124),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z281,Z3862,(R (R (R Z7244 u28 28) u46 46) u110 110),Z281⟩,⟨(R u121 Z1280 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R Z5421 u91 91) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R Z5859 u120 120),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4132 u91 91),(R (R Z7484 u46 46) u110 110),(R u4 Z548 4)⟩,⟨Z1518,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1518,Z1518⟩,⟨Z2321,(R Z5532 u106 106),Z2321,Z2321⟩,⟨Z3242,Z6330,Z3242,Z3242⟩⟩,⟨⟨Z877,(R Z4368 u91 91),(R (R Z7704 u28 28) u64 64),Z877⟩,⟨Z1816,Z5106,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5687,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3475,Z6622,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R (R Z6991 u28 28) u64 64),(R u4 Z146 4)⟩,⟨Z1123,Z4667,Z1123,Z1123⟩,⟨Z2016,Z5352,Z2016,Z2016⟩,⟨(R u53 Z2754 53),Z5801,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3884,Z7295,(R u4 Z352 4)⟩,⟨Z1336,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1336,Z1336⟩,⟨Z2194,(R Z5455 u91 91),Z2194,Z2194⟩,⟨(R u57 Z3000 57),Z5974,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z595,(R Z4178 u124 124),(R Z7567 u28 28),Z595⟩,⟨Z1566,(R (R Z5031 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2415,Z5551,Z2415,Z2415⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z6406 u28 28),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z917,Z4417,(R (R (R Z7727 u28 28) u46 46) u110 110),Z917⟩,⟨(R u68 Z1854 68),Z5136,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2608,(R Z5711 u106 106),Z2608,Z2608⟩,⟨Z3530,(R (R Z6689 u46 46) u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,(R (R Z7078 u46 46) u110 110),(R u68 Z170 68)⟩,⟨(R u87 Z1169 87),Z4692,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2038,(R Z5374 u106 106),Z2038,Z2038⟩,⟨(R Z2805 u120 120),(R Z5820 u124 124),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4076 u15 15) u79 79),(R Z7412 u28 28),(R u1 Z401 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4971 u15 15) u79 79),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2237,(R Z5482 u91 91),Z2237,Z2237⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),Z6074,(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4288,(R (R Z7642 u28 28) u64 64),(R u78 Z681 78)⟩,⟨(R u65 Z1694 65),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u79 79),(R Z5568 u120 120),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3357,(R Z6498 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z999 68),Z4536,(R (R Z7763 u46 46) u110 110),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),(R Z5156 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,Z5738,Z2666,Z2666⟩,⟨Z3595,Z6745,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z6871,(R u65 Z26 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4586 u106 106),(R Z7822 u64 64),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1954,(R Z5183 u120 120),Z1954,Z1954⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z5766 u106 106),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z225,Z3832,(R (R (R Z7169 u46 46) u64 64) u110 110),Z225⟩,⟨(R u57 Z1242 57),(R (R Z4907 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u120 120),Z5401,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2884 u64 64),(R Z5843 u120 120),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4111 u15 15) u79 79) u124 124),Z7461,(R u78 Z478 78)⟩,⟨Z1498,(R (R Z5003 u15 15) u79 79),Z1498,Z1498⟩,⟨(R Z2290 u106 106),(R (R Z5507 u91 91) u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3206,Z6266,Z3206,Z3206⟩⟩,⟨⟨(R u1 Z814 1),(R Z4344 u91 91),(R Z7688 u28 28),(R u1 Z814 1)⟩,⟨Z1787,(R Z5088 u91 91),Z1787,Z1787⟩,⟨Z2497,(R Z5667 u106 106),Z2497,Z2497⟩,⟨Z3427,(R Z6565 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R Z6935 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z4638 u124 124),(R (R Z7844 u46 46) u110 110),Z1105⟩,⟨Z1995,(R Z5325 u91 91),Z1995,Z1995⟩,⟨(R u117 Z2738 117),(R (R Z5784 u106 106) u120 120),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u87 Z317 87),Z3868,(R Z7256 u64 64),(R u87 Z317 87)⟩,⟨Z1296,(R (R Z4941 u15 15) u79 79),Z1296,Z1296⟩,⟨(R Z2131 u106 106),(R Z5425 u91 91),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),(R Z5864 u120 120),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4136,(R Z7501 u28 28),(R u4 Z561 4)⟩,⟨(R u78 Z1534 78),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2345 u110 110),Z5536,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3246,(R Z6346 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z887,(R Z4384 u106 106),(R (R Z7711 u28 28) u64 64),Z887⟩,⟨(R u4 Z1825 4),(R Z5112 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5692,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,(R (R Z6638 u46 46) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3750,(R Z7021 u64 64),(R u4 Z154 4)⟩,⟨Z1127,Z4671,Z1127,Z1127⟩,⟨Z2023,(R Z5359 u120 120),Z2023,Z2023⟩,⟨(R u53 Z2758 53),Z5805,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4049 u15 15) u79 79),Z7337,(R u68 Z366 68)⟩,⟨Z1340,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1340,Z1340⟩,⟨Z2200,(R (R Z5467 u91 91) u106 106),Z2200,Z2200⟩,⟨(R u57 Z3010 57),Z5994,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4184,(R (R Z7608 u46 46) u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1609 32),(R (R Z5035 u15 15) u79 79),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2426 u15 15),(R Z5555 u120 120),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3318,Z6422,Z3318,Z3318⟩⟩,⟨⟨(R Z942 u23 23),Z4472,(R (R Z7731 u28 28) u64 64),(R Z942 u23 23)⟩,⟨(R u68 Z1862 68),Z5141,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z5719,Z2613,Z2613⟩,⟨Z3563,(R (R (R Z6698 u46 46) u64 64) u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3783,(R Z7117 u64 64),(R u68 Z174 68)⟩,⟨(R u87 Z1178 87),Z4708,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2044,(R (R Z5378 u106 106) u120 120),Z2044,Z2044⟩,⟨(R u53 Z2809 53),(R Z5824 u120 120),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7428,(R u65 Z418 65)⟩,⟨Z1447,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1447,Z1447⟩,⟨Z2241,(R Z5486 u91 91),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6094,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4300 u120 120),(R (R Z7648 u46 46) u110 110),(R u78 Z689 78)⟩,⟨Z1712,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1712,Z1712⟩,⟨(R Z2453 u79 79),(R Z5573 u120 120),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3375,(R Z6514 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1008 68),Z4548,(R Z7768 u64 64),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5161 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2672,(R Z5743 u120 120),Z2672,Z2672⟩,⟨Z3615,Z6781,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3621,Z6823,(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z4567 u106 106),(R (R Z7791 u46 46) u110 110),(R u68 Z1016 68)⟩,⟨Z1919,Z5166,Z1919,Z1919⟩,⟨Z2679,(R Z5749 u120 120),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z186 1),Z3801,(R (R (R Z7124 u28 28) u46 46) u110 110),(R u1 Z186 1)⟩,⟨(R u32 Z1193 32),(R Z4719 u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2055,(R Z5386 u120 120),Z2055,Z2055⟩,⟨(R u117 Z2844 117),(R Z5829 u124 124),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4096 u15 15) u79 79),(R Z7435 u28 28),(R u65 Z428 65)⟩,⟨Z1469,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1469,Z1469⟩,⟨Z2250,(R Z5493 u91 91),Z2250,Z2250⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6142,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4312,(R (R Z7663 u46 46) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1734,Z5074,Z1734,Z1734⟩,⟨Z2472,(R Z5584 u124 124),Z2472,Z2472⟩,⟨Z3385,(R Z6526 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R (R Z6879 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z1076,Z4598,(R Z7831 u64 64),Z1076⟩,⟨(R Z1971 u110 110),Z5192,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2725 53),(R Z5773 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3840,(R Z7201 u64 64),Z251⟩,⟨(R u57 Z1251 57),(R (R Z4913 u15 15) u79 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2091 57),(R Z5409 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2926 57),(R Z5849 u120 120),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,(R (R Z4116 u15 15) u79 79),(R Z7473 u64 64),Z517⟩,⟨(R u32 Z1504 32),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2295,Z5525,Z2295,Z2295⟩,⟨Z3230,Z6302,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4356 u91 91) u120 120),(R Z7694 u28 28),(R u65 Z845 65)⟩,⟨Z1802,(R Z5094 u91 91),Z1802,Z1802⟩,⟨(R Z2502 u110 110),(R Z5676 u120 120),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3445,(R (R Z6585 u46 46) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,Z6972,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,Z4651,(R (R (R Z7850 u46 46) u64 64) u110 110),Z1114⟩,⟨Z2005,Z5331,Z2005,Z2005⟩,⟨(R u117 Z2745 117),Z5791,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,(R Z7277 u64 64),(R u4 Z339 4)⟩,⟨(R Z1313 u58 58),(R (R Z4946 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5445 u91 91),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2944 121),(R Z5871 u120 120),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4158,(R (R (R Z7518 u28 28) u46 46) u110 110),(R u68 Z581 68)⟩,⟨(R u78 Z1545 78),(R (R Z5024 u15 15) u79 79),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2403,(R Z5542 u106 106),Z2403,Z2403⟩,⟨Z3259,Z6366,Z3259,Z3259⟩⟩,⟨⟨Z901,Z4396,(R (R (R Z7719 u28 28) u46 46) u110 110),Z901⟩,⟨(R u4 Z1834 4),Z5129,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2581 u58 58),(R Z5698 u120 120),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3501,Z6662,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3758,(R (R (R Z7033 u46 46) u64 64) u110 110),(R u68 Z163 68)⟩,⟨(R u87 Z1161 87),(R Z4679 u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2028,Z5364,Z2028,Z2028⟩,⟨(R u53 Z2763 53),(R (R Z5811 u120 120) u124 124),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4060 u15 15) u79 79),(R Z7351 u28 28),(R u68 Z377 68)⟩,⟨Z1361,(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),Z1361,Z1361⟩,⟨Z2212,(R Z5474 u91 91),Z2212,Z2212⟩,⟨(R u57 Z3015 57),Z6018,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4258,(R Z7633 u28 28),(R u78 Z632 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5041 u15 15) u79 79),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2433,Z5561,Z2433,Z2433⟩,⟨Z3337,Z6466,Z3337,Z3337⟩⟩,⟨⟨Z970,(R Z4502 u124 124),Z7743,Z970⟩,⟨(R u53 Z1874 53),(R Z5148 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,Z5726,Z2635,Z2635⟩,⟨Z3572,Z6719,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z6830 u28 28),(R u1 Z16 1)⟩,⟨(R u53 Z1041 53),(R (R Z4573 u106 106) u120 120),(R Z7802 u64 64),(R u53 Z1041 53)⟩,⟨Z1937,Z5170,Z1937,Z1937⟩,⟨Z2684,(R Z5755 u106 106),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7136 u64 64),(R u65 Z206 65)⟩,⟨(R u32 Z1202 32),(R Z4727 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2065,Z5392,Z2065,Z2065⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z5834 u120 120),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z440,(R (R Z4100 u15 15) u79 79),(R (R (R Z7440 u28 28) u46 46) u110 110),Z440⟩,⟨Z1473,(R (R Z4996 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2258,(R Z5498 u91 91),Z2258,Z2258⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),Z6162,(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z758,(R Z4322 u91 91),(R Z7677 u64 64),Z758⟩,⟨(R Z1760 u106 106),Z5079,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5657,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3413,(R (R Z6532 u28 28) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R (R Z6897 u46 46) u110 110),Z35⟩,⟨Z1088,(R Z4610 u124 124),(R (R Z7837 u46 46) u110 110),Z1088⟩,⟨(R Z1975 u110 110),(R Z5318 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2729 53),(R Z5777 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3859,(R Z7241 u28 28),(R u78 Z269 78)⟩,⟨(R u121 Z1270 121),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z5417,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2930 121),(R Z5854 u124 124),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4126,(R (R Z7479 u46 46) u110 110),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1511 32),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2318 u46 46),(R Z5529 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3234 u64 64),Z6318,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z864,(R Z4364 u91 91),(R (R (R Z7701 u28 28) u46 46) u110 110),Z864⟩,⟨Z1813,(R Z5100 u91 91),Z1813,Z1813⟩,⟨Z2507,(R Z5683 u120 120),Z2507,Z2507⟩,⟨Z3470,Z6602,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R Z6983 u28 28),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,(R Z4660 u120 120),Z1119,Z1119⟩,⟨Z2010,(R Z5336 u120 120),Z2010,Z2010⟩,⟨(R u117 Z2751 117),Z5796,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u4 Z346 4)⟩,⟨Z1326,(R (R Z4950 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2189,(R Z5449 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2981 121),Z5958,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4173 u120 120),(R (R Z7542 u46 46) u110 110),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2409,(R (R Z5548 u106 106) u124 124),Z2409,Z2409⟩,⟨Z3293,Z6390,Z3293,Z3293⟩⟩,⟨⟨Z914,(R Z4412 u124 124),(R (R (R Z7723 u28 28) u46 46) u110 110),Z914⟩,⟨(R u68 Z1848 68),Z5133,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2602,(R Z5704 u120 120),Z2602,Z2602⟩,⟨Z3521,(R (R Z6674 u46 46) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3762,(R Z7052 u64 64),(R u68 Z167 68)⟩,⟨(R u87 Z1165 87),Z4685,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2033,(R Z5369 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2787 117),Z5816,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7397 u64 64),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R (R Z4968 u15 15) u79 79),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2222,(R (R Z5478 u91 91) u124 124),Z2222,Z2222⟩,⟨Z3060,Z6042,Z3060,Z3060⟩⟩,⟨⟨(R Z651 u79 79),(R Z4274 u106 106),(R (R (R Z7639 u28 28) u46 46) u110 110),(R Z651 u79 79)⟩,⟨Z1680,(R (R Z5045 u15 15) u79 79),Z1680,Z1680⟩,⟨Z2441,Z5565,Z2441,Z2441⟩,⟨Z3352,(R Z6493 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z982 4),Z4511,(R (R Z7755 u46 46) u110 110),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),(R (R Z5153 u106 106) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2662,Z5732,Z2662,Z2662⟩,⟨Z3591,Z6740,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z6857,(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R (R Z4580 u106 106) u124 124),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),Z5176,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5759 u106 106),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R Z7162 u64 64),(R u65 Z214 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z4732,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2078,Z5396,Z2078,Z2078⟩,⟨(R Z2880 u64 64),(R Z5839 u120 120),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4108 u15 15) u79 79) u120 120),(R (R Z7449 u46 46) u110 110),(R Z462 u14 14)⟩,⟨Z1495,(R (R Z5000 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2273,(R (R Z5504 u91 91) u120 120),Z2273,Z2273⟩,⟨Z3197,(R (R Z6218 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4332 u91 91) u106 106),(R (R Z7683 u46 46) u110 110),(R u78 Z797 78)⟩,⟨(R Z1764 u106 106),(R Z5084 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2488,(R Z5664 u106 106),Z2488,Z2488⟩,⟨Z3422,(R (R Z6553 u46 46) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3707,Z6910,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,Z4622,(R Z7841 u64 64),Z1100⟩,⟨Z1984,(R Z5322 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2735 53),(R Z5781 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3863,(R Z7245 u28 28),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1282 u91 91),(R (R (R Z4937 u15 15) u79 79) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),(R Z5422 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z5860 u124 124),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4133,(R (R (R Z7485 u46 46) u64 64) u110 110),(R u4 Z551 4)⟩,⟨Z1531,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1531,Z1531⟩,⟨Z2334,Z5533,Z2334,Z2334⟩,⟨Z3243,(R (R Z6334 u46 46) u110 110),Z3243,Z3243⟩⟩,⟨⟨Z879,Z4374,(R Z7706 u28 28),Z879⟩,⟨Z1817,Z5107,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5689 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3477,(R Z6626 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3738,(R Z7000 u64 64),(R u4 Z148 4)⟩,⟨Z1124,Z4668,Z1124,Z1124⟩,⟨Z2018,(R Z5353 u106 106),Z2018,Z2018⟩,⟨(R u53 Z2755 53),Z5802,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R Z7296 u28 28),(R u4 Z353 4)⟩,⟨Z1337,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1337,Z1337⟩,⟨Z2195,(R Z5456 u91 91),Z2195,Z2195⟩,⟨(R u57 Z3001 57),Z5978,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,(R Z4180 u124 124),(R Z7582 u28 28),Z599⟩,⟨(R u87 Z1594 87),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2418,Z5552,Z2418,Z2418⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z6410,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z938 u23 23),Z4418,(R (R (R Z7728 u28 28) u46 46) u110 110),(R Z938 u23 23)⟩,⟨(R u68 Z1857 68),Z5137,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2609,(R (R Z5713 u106 106) u120 120),Z2609,Z2609⟩,⟨Z3531,(R (R Z6690 u46 46) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,Z7087,(R u68 Z171 68)⟩,⟨(R u87 Z1172 87),(R Z4696 u120 120),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2040,(R Z5375 u106 106),Z2040,Z2040⟩,⟨Z2806,Z5821,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4080 u15 15) u79 79),(R Z7422 u64 64),(R u1 Z402 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z4972 u15 15) u79 79),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2238,(R Z5483 u91 91),Z2238,Z2238⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),Z6078,(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4290,Z7645,(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),(R (R Z5049 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u79 79),Z5570,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3359,(R Z6502 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4540 u120 120),(R (R Z7764 u46 46) u110 110),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z5157,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,(R Z5739 u120 120),Z2667,Z2667⟩,⟨Z3596,(R Z6747 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z6872,(R u65 Z27 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4587 u106 106),(R Z7826 u64 64),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1957,Z5185,Z1957,Z1957⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5767 u106 106),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z228,Z3833,(R Z7172 u64 64),Z228⟩,⟨(R u57 Z1244 57),(R (R Z4909 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u120 120),Z5402,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2885 u64 64),(R Z5844 u124 124),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4112 u15 15) u79 79) u124 124),Z7466,(R Z490 u106 106)⟩,⟨Z1499,(R (R Z5004 u15 15) u79 79),Z1499,Z1499⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5508 u91 91),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3207 u110 110),Z6270,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4346 u91 91),(R Z7689 u28 28),(R u1 Z817 1)⟩,⟨Z1788,(R Z5090 u91 91),Z1788,Z1788⟩,⟨Z2498,(R (R Z5669 u106 106) u124 124),Z2498,Z2498⟩,⟨Z3428,(R Z6566 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,Z6940,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,Z4641,(R (R (R Z7845 u46 46) u64 64) u110 110),Z1107⟩,⟨Z1998,(R Z5326 u91 91),Z1998,Z1998⟩,⟨(R u117 Z2740 117),(R (R Z5785 u106 106) u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u87 Z323 87),Z3873,(R (R Z7261 u46 46) u110 110),(R u87 Z323 87)⟩,⟨Z1305,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1305,Z1305⟩,⟨Z2138,(R Z5426 u91 91),Z2138,Z2138⟩,⟨(R u121 Z2940 121),(R Z5865 u120 120),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4148,Z7502,(R u4 Z564 4)⟩,⟨Z1535,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1535,Z1535⟩,⟨(R Z2346 u110 110),Z5537,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3247,Z6350,Z3247,Z3247⟩⟩,⟨⟨Z888,Z4386,(R Z7713 u28 28),Z888⟩,⟨(R u4 Z1827 4),Z5113,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5693,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,Z6642,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3753,(R (R Z7023 u46 46) u110 110),(R u4 Z158 4)⟩,⟨Z1128,Z4672,Z1128,Z1128⟩,⟨Z2024,(R Z5360 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2759 53),Z5806,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4051 u15 15) u79 79),(R Z7342 u64 64),(R u68 Z367 68)⟩,⟨Z1353,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1353,Z1353⟩,⟨Z2202,(R (R (R Z5469 u91 91) u106 106) u120 120),Z2202,Z2202⟩,⟨(R u57 Z3011 57),Z6002,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4186,(R Z7622 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1614 32),(R (R Z5036 u15 15) u79 79),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2428,(R Z5556 u124 124),Z2428,Z2428⟩,⟨Z3319,Z6430,Z3319,Z3319⟩⟩,⟨⟨(R u87 Z944 87),(R Z4475 u106 106),(R (R Z7732 u28 28) u64 64),(R u87 Z944 87)⟩,⟨(R u68 Z1863 68),Z5142,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2621,(R Z5721 u120 120),Z2621,Z2621⟩,⟨Z3564,(R (R (R Z6700 u46 46) u64 64) u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3784,(R Z7118 u28 28),Z175⟩,⟨(R u87 Z1179 87),(R Z4714 u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2046,(R Z5380 u106 106),Z2046,Z2046⟩,⟨(R u53 Z2817 53),(R Z5825 u124 124),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4088 u15 15) u79 79),(R (R Z7430 u46 46) u110 110),(R u65 Z421 65)⟩,⟨Z1450,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1450,Z1450⟩,⟨Z2242,(R Z5487 u91 91),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6100 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4302 u124 124),Z7649,(R u78 Z692 78)⟩,⟨Z1720,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1720,Z1720⟩,⟨Z2454,(R Z5574 u124 124),Z2454,Z2454⟩,⟨Z3376,(R Z6515 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1010 68),Z4552,(R (R Z7778 u46 46) u110 110),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),(R Z5162 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2674,(R Z5744 u124 124),Z2674,Z2674⟩,⟨Z3616,Z6787,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3629,Z6827,(R u1 Z13 1)⟩,⟨Z1023,(R Z4569 u106 106),(R (R (R Z7793 u46 46) u64 64) u110 110),Z1023⟩,⟨Z1924,Z5167,Z1924,Z1924⟩,⟨Z2680,Z5752,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z192 1),Z3803,(R Z7126 u28 28),(R u1 Z192 1)⟩,⟨(R u32 Z1196 32),(R Z4722 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2056,Z5388,Z2056,Z2056⟩,⟨(R u117 (R u87 Z2845 87) 117),Z5830,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4097 u15 15) u79 79),(R Z7437 u28 28),(R u65 Z430 65)⟩,⟨Z1470,(R (R Z4993 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2252,(R Z5494 u91 91),Z2252,Z2252⟩,⟨Z3158,Z6146,Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4314 u91 91),(R Z7672 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨Z1735,Z5076,Z1735,Z1735⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5585 u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3386,(R (R Z6529 u28 28) u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R (R (R Z6880 u46 46) u64 64) u110 110),(R u65 Z32 65)⟩,⟨Z1077,Z4600,(R Z7832 u64 64),Z1077⟩,⟨(R Z1972 u110 110),(R Z5313 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2726 53),(R Z5774 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3841,Z7220,(R Z254 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z4914 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2093 57),Z5410,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2927 57),(R Z5851 u124 124),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,(R (R Z4118 u15 15) u79 79),Z7474,Z523⟩,⟨Z1505,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1505,Z1505⟩,⟨Z2308,Z5526,Z2308,Z2308⟩,⟨Z3231,(R Z6306 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4358 u91 91) u124 124),(R Z7695 u28 28),(R u65 Z849 65)⟩,⟨Z1803,(R Z5095 u91 91),Z1803,Z1803⟩,⟨(R Z2503 u110 110),(R Z5677 u124 124),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3446,Z6594,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,Z6976,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,Z4652,(R (R (R Z7851 u46 46) u64 64) u110 110),Z1116⟩,⟨Z2007,Z5332,Z2007,Z2007⟩,⟨(R u117 Z2747 117),(R Z5792 u120 120),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7280,(R u4 Z340 4)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z4947 u15 15) u79 79),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5446 u91 91),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2945 121),(R Z5872 u124 124),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4161,(R Z7520 u28 28),(R u68 Z583 68)⟩,⟨(R u78 Z1546 78),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2404,(R Z5544 u106 106),Z2404,Z2404⟩,⟨Z3260,Z6374,Z3260,Z3260⟩⟩,⟨⟨Z908,Z4398,(R Z7720 u28 28),Z908⟩,⟨(R u4 Z1836 4),Z5130,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2582 u58 58),(R Z5699 u124 124),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3503,Z6666,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3759,(R Z7035 u64 64),(R u68 Z164 68)⟩,⟨(R u87 Z1162 87),(R Z4680 u120 120),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2029,Z5365,Z2029,Z2029⟩,⟨(R u117 Z2784 117),(R Z5812 u120 120),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4061 u15 15) u79 79) u91 91),(R (R Z7352 u28 28) u64 64),(R u68 Z378 68)⟩,⟨(R Z1362 u28 28),(R (R (R Z4964 u15 15) u79 79) u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2217,(R Z5475 u91 91),Z2217,Z2217⟩,⟨(R u121 Z3036 121),Z6022,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4266,(R Z7634 u28 28),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5042 u15 15) u79 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2435,(R Z5562 u120 120),Z2435,Z2435⟩,⟨Z3339,Z6470,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z973 4),Z4506,(R (R Z7744 u46 46) u110 110),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z5150 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2658,(R Z5728 u120 120),Z2658,Z2658⟩,⟨Z3574,Z6725,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z6831 u28 28),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R (R Z4574 u106 106) u120 120),(R (R Z7804 u46 46) u110 110),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),Z5171,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2689,(R Z5756 u106 106),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z207 65),Z3826,Z7155,(R u65 Z207 65)⟩,⟨(R Z1205 u23 23),(R Z4728 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2067,(R Z5393 u120 120),Z2067,Z2067⟩,⟨Z2865,(R Z5836 u124 124),Z2865,Z2865⟩⟩,⟨⟨Z450,(R (R Z4104 u15 15) u79 79),(R Z7441 u28 28),Z450⟩,⟨Z1474,(R (R Z4997 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2259,(R (R Z5499 u91 91) u120 120),Z2259,Z2259⟩,⟨(R (R Z3182 u46 46) u64 64),Z6174,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4326 u91 91),(R (R Z7678 u46 46) u110 110),(R u32 Z777 32)⟩,⟨Z1761,Z5080,Z1761,Z1761⟩,⟨Z2485,(R Z5659 u120 120),Z2485,Z2485⟩,⟨Z3415,Z6542,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,Z6898,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z4612 u124 124),(R (R Z7838 u46 46) u110 110),Z1090⟩,⟨(R Z1976 u110 110),(R Z5319 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2731 53),(R Z5778 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3860,(R Z7242 u28 28),(R u78 Z274 78)⟩,⟨(R u121 Z1271 121),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),(R Z5419 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),Z5855,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4128,(R Z7482 u64 64),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1513 32),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2319 u46 46),Z5530,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3235 u64 64),Z6322,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z873,(R Z4366 u91 91),(R Z7702 u28 28),Z873⟩,⟨Z1814,(R Z5101 u91 91),Z1814,Z1814⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5684 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,Z6606,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R Z6986 u28 28),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1120,Z4665,Z1120,Z1120⟩,⟨Z2012,Z5338,Z2012,Z2012⟩,⟨(R u117 Z2752 117),(R Z5798 u120 120),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R Z7291 u64 64),(R u4 Z347 4)⟩,⟨Z1328,(R (R Z4951 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2190,(R (R Z5451 u91 91) u124 124),Z2190,Z2190⟩,⟨(R (R Z2998 u106 106) u124 124),Z5962,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4174 u120 120),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u68 Z590 68)⟩,⟨(R u32 Z1557 32),(R (R Z5029 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2412,(R Z5549 u106 106),Z2412,Z2412⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6394,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z915,Z4414,(R Z7724 u28 28),Z915⟩,⟨(R u68 Z1851 68),(R Z5134 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2606,(R Z5706 u124 124),Z2606,Z2606⟩,⟨Z3527,Z6682,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,Z7056,(R u68 Z168 68)⟩,⟨(R u87 Z1166 87),Z4686,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2034,Z5371,Z2034,Z2034⟩,⟨(R u117 Z2788 117),Z5817,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4066 u15 15) u79 79),(R Z7400 u28 28),(R u1 Z392 1)⟩,⟨Z1367,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1367,Z1367⟩,⟨Z2224,(R Z5479 u91 91),Z2224,Z2224⟩,⟨(R (R Z3073 u58 58) u64 64),Z6046,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4278,(R Z7640 u28 28),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R (R Z5046 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,Z5566,Z2444,Z2444⟩,⟨Z3353,(R Z6495 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z986 4),Z4512,(R (R Z7759 u46 46) u110 110),(R u4 Z986 4)⟩,⟨(R u53 Z1888 53),(R (R Z5154 u106 106) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2663,(R Z5735 u124 124),Z2663,Z2663⟩,⟨Z3593,Z6742,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z6861,(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R Z4582 u106 106),(R (R Z7819 u46 46) u110 110),(R u117 Z1058 117)⟩,⟨(R Z1950 u46 46),Z5177,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z5761 u106 106),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R Z7166 u64 64),(R u65 Z218 65)⟩,⟨Z1235,(R (R Z4905 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2079 u120 120),Z5397,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2881 u64 64),Z5841,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4109 u15 15) u79 79) u124 124),(R Z7452 u64 64),(R Z466 u14 14)⟩,⟨Z1496,(R (R Z5001 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2275,(R (R Z5505 u91 91) u120 120),Z2275,Z2275⟩,⟨Z3199,Z6226,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z799 78),(R Z4336 u91 91),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u78 Z799 78)⟩,⟨Z1765,Z5086,Z1765,Z1765⟩,⟨Z2489,(R Z5665 u106 106),Z2489,Z2489⟩,⟨Z3424,(R (R Z6554 u46 46) u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,Z6914,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,Z4624,(R Z7842 u64 64),Z1101⟩,⟨Z1985,(R (R Z5323 u91 91) u120 120),Z1985,Z1985⟩,⟨(R u53 Z2736 53),(R Z5782 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3864,(R Z7246 u28 28),(R Z303 u15 15)⟩,⟨Z1288,(R (R Z4938 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5423 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),(R Z5861 u124 124),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4134,(R Z7487 u64 64),(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2342 u110 110),Z5534,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3244,Z6338,Z3244,Z3244⟩⟩,⟨⟨Z882,Z4379,(R Z7707 u28 28),Z882⟩,⟨Z1818,Z5108,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5690 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,Z6630,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3739,(R (R Z7005 u46 46) u110 110),(R u4 Z152 4)⟩,⟨Z1125,Z4669,Z1125,Z1125⟩,⟨Z2021,Z5355,Z2021,Z2021⟩,⟨(R u53 Z2756 53),(R Z5803 u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R Z7309 u28 28),(R u68 Z361 68)⟩,⟨Z1338,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1338,Z1338⟩,⟨Z2196,(R Z5457 u91 91),Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R Z5986 u28 28),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z618,Z4181,(R (R (R Z7584 u28 28) u46 46) u110 110),Z618⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5033 u15 15) u79 79) u124 124),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R Z2423 u15 15),Z5553,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6414,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z940 u23 23),Z4419,(R (R (R (R Z7729 u28 28) u46 46) u64 64) u110 110),(R Z940 u23 23)⟩,⟨(R u68 Z1859 68),Z5139,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2610,(R (R Z5714 u106 106) u124 124),Z2610,Z2610⟩,⟨Z3548,(R (R Z6694 u46 46) u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,(R Z7107 u28 28),(R u68 Z172 68)⟩,⟨(R u87 Z1176 87),(R Z4700 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2041,(R Z5376 u106 106),Z2041,Z2041⟩,⟨(R u53 Z2807 53),Z5822,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7423 u28 28),(R u1 Z405 1)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4973 u15 15) u79 79),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2239,(R (R Z5484 u91 91) u120 120),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6082,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4294,Z7646,(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),(R (R Z5050 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u79 79),Z5571,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3372,(R Z6510 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4544 u124 124),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z5158,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,(R Z5740 u124 124),Z2668,Z2668⟩,⟨Z3613,Z6761,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R Z6873 u64 64),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4588 u106 106),(R (R Z7827 u46 46) u110 110),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1963,Z5186,Z1963,Z1963⟩,⟨(R u53 Z2721 53),(R Z5768 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z244,Z3835,Z7176,Z244⟩,⟨(R u57 Z1245 57),(R (R Z4910 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z5404 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z5845,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R (R Z4113 u15 15) u79 79),Z7468,Z493⟩,⟨Z1500,(R (R Z5005 u15 15) u79 79),Z1500,Z1500⟩,⟨(R (R Z2292 u106 106) u124 124),Z5521,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3208 u110 110),Z6286,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z833,(R Z4348 u91 91),(R Z7691 u28 28),Z833⟩,⟨Z1789,(R Z5091 u91 91),Z1789,Z1789⟩,⟨Z2499,(R Z5671 u106 106),Z2499,Z2499⟩,⟨Z3430,Z6574,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z6943,Z88⟩,⟨Z1108,Z4644,(R Z7847 u64 64),Z1108⟩,⟨Z2000,Z5328,Z2000,Z2000⟩,⟨(R u117 Z2741 117),(R (R Z5787 u106 106) u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3874,(R (R Z7268 u46 46) u110 110),(R Z329 u79 79)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z4943 u15 15) u79 79),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z2140,(R (R Z5427 u91 91) u120 120),Z2140,Z2140⟩,⟨(R u121 Z2941 121),(R Z5866 u124 124),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4150 u106 106),(R Z7512 u28 28),(R u68 Z574 68)⟩,⟨(R u78 Z1536 78),(R (R Z5021 u15 15) u79 79),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2347,(R Z5538 u120 120),Z2347,Z2347⟩,⟨Z3256,Z6354,Z3256,Z3256⟩⟩,⟨⟨Z895,Z4388,(R Z7715 u28 28),Z895⟩,⟨(R u4 Z1828 4),Z5114,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2560,(R Z5694 u120 120),Z2560,Z2560⟩,⟨Z3495,Z6646,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3754,Z7025,(R u68 Z160 68)⟩,⟨(R u87 Z1157 87),Z4674,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2025,Z5361,Z2025,Z2025⟩,⟨(R u53 Z2760 53),(R Z5807 u120 120),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4052 u15 15) u79 79),(R Z7346 u28 28),(R u68 Z371 68)⟩,⟨Z1355,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1355,Z1355⟩,⟨Z2206,(R (R (R Z5470 u91 91) u106 106) u124 124),Z2206,Z2206⟩,⟨(R u57 Z3012 57),Z6006,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4188,(R Z7626 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1620 32),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2429,Z5557,Z2429,Z2429⟩,⟨Z3321,(R (R Z6434 u46 46) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u87 Z950 87),Z4490,Z7736,(R u87 Z950 87)⟩,⟨(R u68 Z1864 68),Z5143,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2622,(R Z5722 u124 124),Z2622,Z2622⟩,⟨Z3566,Z6702,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3789,(R Z7120 u28 28),(R u1 Z176 1)⟩,⟨(R u87 Z1180 87),(R Z4716 u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2047,(R Z5381 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2818 53),Z5826,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4089 u15 15) u79 79),Z7431,(R u65 Z422 65)⟩,⟨Z1453,(R (R Z4977 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2243,(R Z5488 u91 91),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6102,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4305,Z7650,(R u78 Z695 78)⟩,⟨Z1723,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1723,Z1723⟩,⟨Z2459,Z5576,Z2459,Z2459⟩,⟨Z3380,(R (R (R Z6517 u28 28) u46 46) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4556 u106 106),(R (R Z7783 u46 46) u110 110),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z5163,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2675,Z5745,Z2675,Z2675⟩,⟨Z3617,(R Z6792 u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z6828 u64 64),(R u1 Z14 1)⟩,⟨(R u53 Z1030 53),(R Z4571 u106 106),Z7797,(R u53 Z1030 53)⟩,⟨Z1928,(R Z5168 u120 120),Z1928,Z1928⟩,⟨Z2681,(R Z5753 u106 106),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z193 1),Z3806,(R (R Z7127 u28 28) u64 64),(R u1 Z193 1)⟩,⟨(R u32 Z1197 32),(R Z4724 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2058,Z5390,Z2058,Z2058⟩,⟨(R u117 Z2846 117),(R (R Z5832 u120 120) u124 124),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4098 u15 15) u79 79),(R Z7438 u28 28),(R u65 Z431 65)⟩,⟨Z1471,(R (R Z4994 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2254,(R (R Z5495 u91 91) u120 120),Z2254,Z2254⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z6150,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4315 u91 91),(R (R Z7674 u46 46) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1744,Z5077,Z1744,Z1744⟩,⟨(R (R Z2477 u46 46) u64 64),Z5586,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3390,(R (R Z6530 u28 28) u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R Z6883 u64 64),(R u65 Z33 65)⟩,⟨Z1082,Z4602,(R (R Z7833 u46 46) u110 110),Z1082⟩,⟨Z1973,(R Z5315 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2727 53),(R (R Z5775 u106 106) u120 120),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3854,(R Z7226 u64 64),(R u78 Z263 78)⟩,⟨(R u57 Z1254 57),(R (R Z4915 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),(R Z5414 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z5852,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4119 u15 15) u79 79),(R (R Z7475 u46 46) u110 110),(R (R Z540 u79 79) u91 91)⟩,⟨Z1507,(R (R Z5010 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2310,Z5527,Z2310,Z2310⟩,⟨(R Z3232 u64 64),Z6310,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4360 u91 91) u124 124),(R (R Z7696 u28 28) u64 64),(R u65 Z851 65)⟩,⟨Z1805,(R Z5097 u91 91),Z1805,Z1805⟩,⟨(R Z2504 u110 110),Z5679,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3447,(R Z6597 u64 64),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R Z6981 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1117,(R Z4657 u120 120),Z1117,Z1117⟩,⟨Z2008,Z5333,Z2008,Z2008⟩,⟨(R u117 Z2748 117),(R Z5793 u124 124),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R Z7282 u64 64),(R u4 Z341 4)⟩,⟨Z1322,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5447 u91 91),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2977 121),Z5947,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4163,(R (R Z7521 u28 28) u64 64),(R u68 Z586 68)⟩,⟨(R Z1548 u96 96),(R (R (R Z5026 u15 15) u79 79) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2406,(R Z5545 u106 106),Z2406,Z2406⟩,⟨Z3261,Z6382,Z3261,Z3261⟩⟩,⟨⟨Z911,(R Z4406 u120 120),(R Z7721 u28 28),Z911⟩,⟨(R u4 Z1837 4),Z5131,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2585 u58 58),Z5701,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3505,(R Z6670 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3760,(R Z7036 u64 64),(R u68 Z165 68)⟩,⟨(R u87 Z1163 87),(R Z4682 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2030,Z5366,Z2030,Z2030⟩,⟨(R u117 Z2785 117),(R Z5813 u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z7387 u64 64),(R u68 Z379 68)⟩,⟨(R Z1363 u28 28),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2220,(R Z5476 u91 91),Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z6028 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4270,(R Z7635 u28 28),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R (R Z5043 u15 15) u79 79) u120 120),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2438,(R Z5563 u124 124),Z2438,Z2438⟩,⟨Z3341,Z6474,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z976 4),Z4508,(R Z7753 u64 64),(R u4 Z976 4)⟩,⟨(R u53 Z1883 53),(R Z5151 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2660,(R Z5729 u124 124),Z2660,Z2660⟩,⟨Z3575,(R Z6730 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R (R Z6835 u28 28) u46 46) u110 110),(R u65 Z20 65)⟩,⟨(R Z1044 u23 23),(R (R Z4576 u106 106) u120 120),Z7806,(R Z1044 u23 23)⟩,⟨(R Z1946 u46 46),Z5172,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2692,(R (R Z5757 u106 106) u120 120),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R Z7157 u64 64),(R u65 Z208 65)⟩,⟨(R u87 Z1209 87),Z4730,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2071,(R Z5394 u124 124),Z2071,Z2071⟩,⟨Z2875,Z5837,Z2875,Z2875⟩⟩,⟨⟨Z456,(R (R (R Z4105 u15 15) u79 79) u120 120),(R Z7442 u28 28),Z456⟩,⟨Z1476,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1476,Z1476⟩,⟨Z2264,(R (R Z5500 u91 91) u124 124),Z2264,Z2264⟩,⟨(R (R Z3183 u46 46) u58 58),Z6210,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4328 u91 91),(R Z7681 u64 64),(R u32 Z778 32)⟩,⟨(R Z1762 u106 106),Z5081,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2486,(R Z5660 u124 124),Z2486,Z2486⟩,⟨Z3417,Z6546,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,(R Z6900 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,Z4616,(R (R (R Z7839 u46 46) u64 64) u110 110),Z1093⟩,⟨Z1977,(R Z5320 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2732 53),(R (R Z5779 u106 106) u120 120),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,Z3861,(R Z7243 u28 28),Z277⟩,⟨(R u121 Z1279 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),(R Z5420 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),Z5856,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R Z4130 u91 91),(R (R Z7483 u46 46) u110 110),Z546⟩,⟨(R u32 Z1515 32),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2320 u46 46),Z5531,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3237,Z6326,Z3237,Z3237⟩⟩,⟨⟨Z875,(R Z4367 u91 91),(R Z7703 u28 28),Z875⟩,⟨Z1815,(R Z5105 u106 106),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5686,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,(R (R Z6614 u46 46) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R (R (R Z6988 u28 28) u46 46) u110 110),(R u4 Z144 4)⟩,⟨Z1122,Z4666,Z1122,Z1122⟩,⟨Z2014,Z5339,Z2014,Z2014⟩,⟨Z2753,Z5800,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3883,(R Z7292 u64 64),(R u4 Z351 4)⟩,⟨Z1335,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1335,Z1335⟩,⟨Z2193,(R Z5453 u91 91),Z2193,Z2193⟩,⟨Z2999,Z5966,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R Z4176 u120 120),(R Z7566 u64 64),(R u68 Z592 68)⟩,⟨(R u32 Z1560 32),(R (R Z5030 u15 15) u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2413,(R Z5550 u106 106),Z2413,Z2413⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6398 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z916,Z4416,(R (R Z7726 u28 28) u64 64),Z916⟩,⟨(R u68 Z1853 68),(R Z5135 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2607,Z5707,Z2607,Z2607⟩,⟨Z3528,(R Z6685 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,(R Z7071 u28 28),(R u68 Z169 68)⟩,⟨(R u87 Z1167 87),Z4690,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2036,(R Z5373 u106 106),Z2036,Z2036⟩,⟨(R u117 Z2789 117),(R Z5819 u120 120),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4068 u15 15) u79 79),(R Z7410 u64 64),(R u1 Z398 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4970 u15 15) u79 79),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2236,(R Z5481 u91 91),Z2236,Z2236⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),Z6054,(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4282,(R Z7641 u28 28),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2448,Z5567,Z2448,Z2448⟩,⟨Z3355,(R Z6497 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z989 4),Z4532,(R Z7762 u64 64),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z5155 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2665,Z5736,Z2665,Z2665⟩,⟨Z3594,Z6743,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R Z6868 u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R Z4584 u106 106),Z7821,(R u117 Z1059 117)⟩,⟨Z1951,Z5182,Z1951,Z1951⟩,⟨(R Z2716 u124 124),(R Z5763 u106 106),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3831,(R (R Z7168 u46 46) u110 110),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u120 120),(R Z5399 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2883 u64 64),Z5842,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4110 u15 15) u79 79) u124 124),(R (R Z7457 u46 46) u110 110),(R u78 Z472 78)⟩,⟨Z1497,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1497,Z1497⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5506 u91 91) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3205 u110 110),Z6238,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4338 u91 91),(R Z7687 u64 64),(R (R Z809 u79 79) u96 96)⟩,⟨Z1782,Z5087,Z1782,Z1782⟩,⟨Z2490,(R Z5666 u106 106),Z2490,Z2490⟩,⟨Z3425,Z6562,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,Z6934,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,Z4626,(R (R Z7843 u46 46) u110 110),Z1104⟩,⟨Z1986,(R (R Z5324 u91 91) u124 124),Z1986,Z1986⟩,⟨(R u117 Z2737 117),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3866,(R (R Z7247 u28 28) u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨Z1294,(R (R Z4940 u15 15) u79 79),Z1294,Z1294⟩,⟨(R u121 Z2128 121),(R Z5424 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z5862,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4135,(R Z7488 u64 64),(R u4 Z557 4)⟩,⟨Z1533,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1533,Z1533⟩,⟨(R Z2344 u110 110),Z5535,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3245,Z6342,Z3245,Z3245⟩⟩,⟨⟨Z885,(R Z4382 u106 106),(R (R (R Z7708 u28 28) u46 46) u110 110),Z885⟩,⟨(R u4 Z1822 4),Z5110,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5691,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,Z6634,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3741,(R (R Z7018 u46 46) u110 110),(R u4 Z153 4)⟩,⟨Z1126,Z4670,Z1126,Z1126⟩,⟨Z2022,Z5356,Z2022,Z2022⟩,⟨(R u53 Z2757 53),(R Z5804 u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3958 u120 120),(R Z7332 u28 28),(R u68 Z365 68)⟩,⟨Z1339,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1339,Z1339⟩,⟨Z2198,(R Z5458 u91 91),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z5990,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z619,Z4182,(R Z7586 u28 28),Z619⟩,⟨(R u32 Z1608 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2424 u15 15),Z5554,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3317,Z6418,Z3317,Z3317⟩⟩,⟨⟨Z941,Z4420,(R Z7730 u28 28),Z941⟩,⟨(R u68 Z1860 68),Z5140,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2611,Z5717,Z2611,Z2611⟩,⟨Z3550,(R (R (R Z6697 u46 46) u64 64) u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3782,(R (R Z7114 u46 46) u110 110),(R u68 Z173 68)⟩,⟨(R u87 Z1177 87),Z4704,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2042,(R Z5377 u106 106),Z2042,Z2042⟩,⟨(R u53 Z2808 53),Z5823,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4083 u15 15) u79 79) u106 106),Z7424,(R u65 Z415 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4974 u15 15) u79 79),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2240,(R (R Z5485 u91 91) u124 124),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6086 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4298 u120 120),Z7647,(R u78 Z686 78)⟩,⟨Z1706,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),Z1706,Z1706⟩,⟨(R Z2452 u79 79),Z5572,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3373,(R Z6513 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1006 68),Z4545,(R Z7767 u64 64),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5159,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,Z5741,Z2671,Z2671⟩,⟨Z3614,(R Z6768 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R (R Z6874 u46 46) u110 110),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z4594,(R (R Z7828 u46 46) u110 110),(R u117 Z1067 117)⟩,⟨Z1966,(R Z5189 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2722 53),(R (R Z5770 u106 106) u120 120),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3837,(R Z7177 u28 28),(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z5407,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),(R (R Z5847 u120 120) u124 124),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4114 u15 15) u79 79),Z7469,(R Z514 u15 15)⟩,⟨(R u32 Z1501 32),(R (R Z5006 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2293 u124 124),Z5523,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3209 u110 110),Z6294,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4352 u91 91),(R Z7692 u28 28),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5092 u91 91) u106 106),Z1790,Z1790⟩,⟨Z2500,Z5674,Z2500,Z2500⟩,⟨Z3441,Z6578,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3716,(R Z6945 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,Z4648,(R Z7848 u64 64),Z1110⟩,⟨Z2001,Z5329,Z2001,Z2001⟩,⟨(R u117 Z2742 117),(R Z5788 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3875,Z7275,Z334⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z4944 u15 15) u79 79),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z2145,(R Z5443 u91 91),Z2145,Z2145⟩,⟨(R u121 Z2942 121),Z5868,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4152 u106 106),(R Z7513 u28 28),(R u68 Z577 68)⟩,⟨(R u78 Z1543 78),(R (R Z5022 u15 15) u79 79),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2401,(R Z5539 u124 124),Z2401,Z2401⟩,⟨Z3257,(R Z6358 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z897,Z4393,(R (R Z7717 u28 28) u64 64),Z897⟩,⟨(R u4 Z1831 4),Z5127,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2573,(R Z5695 u124 124),Z2573,Z2573⟩,⟨Z3496,Z6654,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R Z7026 u64 64),(R u68 Z161 68)⟩,⟨(R u87 Z1158 87),Z4676,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2026,Z5362,Z2026,Z2026⟩,⟨(R u53 Z2761 53),(R Z5808 u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4057 u15 15) u79 79),(R Z7347 u28 28),(R u68 Z372 68)⟩,⟨Z1358,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1358,Z1358⟩,⟨Z2207,(R (R Z5472 u91 91) u106 106),Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z6010,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4254 u91 91),(R (R Z7627 u46 46) u110 110),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R Z5039 u15 15) u79 79) u124 124),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2430,Z5559,Z2430,Z2430⟩,⟨Z3323,Z6438,Z3323,Z3323⟩⟩,⟨⟨(R u87 Z956 87),(R Z4498 u120 120),(R Z7740 u64 64),(R u87 Z956 87)⟩,⟨Z1865,(R Z5144 u120 120),Z1865,Z1865⟩,⟨Z2623,Z5723,Z2623,Z2623⟩,⟨Z3568,(R Z6710 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3799,(R Z7122 u28 28),(R u1 Z180 1)⟩,⟨(R u87 Z1181 87),(R Z4717 u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2052,Z5382,Z2052,Z2052⟩,⟨(R u53 Z2820 53),Z5827,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4091 u15 15) u79 79),(R Z7433 u64 64),(R u65 Z424 65)⟩,⟨Z1459,(R (R Z4978 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2245,(R (R Z5490 u91 91) u120 120),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6110,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4306,(R Z7651 u64 64),(R u78 Z699 78)⟩,⟨Z1726,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1726,Z1726⟩,⟨Z2461,(R Z5582 u120 120),Z2461,Z2461⟩,⟨Z3382,(R (R (R Z6518 u28 28) u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4565 u106 106),(R (R Z7787 u46 46) u110 110),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z5164,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,(R (R Z5747 u120 120) u124 124),Z2677,Z2677⟩,⟨Z3619,(R Z6807 u28 28),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35806 ok35806)
