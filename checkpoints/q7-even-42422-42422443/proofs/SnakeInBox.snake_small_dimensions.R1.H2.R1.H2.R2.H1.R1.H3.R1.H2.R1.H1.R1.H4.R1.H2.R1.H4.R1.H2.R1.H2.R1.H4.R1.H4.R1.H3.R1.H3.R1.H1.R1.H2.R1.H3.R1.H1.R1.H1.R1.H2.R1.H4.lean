import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s18410 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026916379263418414) (lf 90117) (lf 90117)) (node (lf 11363716797751741530148) (lf 124809469067276) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076870068535266394310) (lf 738671705970737172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251)) (node (node (lf 81000833945388945089052676) (lf 123153624596532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 5973286981) (lf 127558583386144) (lf 5973286981) (lf 5973286981)) (node (lf 16175177937) (lf 107756703186970) (lf 16175177937) (lf 16175177937)) (lf 8926494772)) (node (node (lf 1677910037) (lf 117656066375738) (lf 1677910037) (lf 1677910037)) (node (lf 1080987069898653896) (lf 127558584352872) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 14093884496544902529086) (lf 972891874627551264) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 95661135872028)) (node (node (lf 1368103) (lf 1008923972597448790) (lf 1368103) (lf 1368103)) (node (lf 12765696388194831515674) (lf 7305586271203111387150) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227961) (lf 16107143196))) (node (node (node (lf 1597587) (lf 1080983769014026286) (lf 1597587) (lf 1597587)) (node (lf 66524279119913) (lf 124804502323220) (lf 66524279119913) (lf 66524279119913)) (node (lf 1080992019110232232) (lf 7969885233938512265236) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506559)) (node (node (lf 783705509597364358) (lf 963882476215304246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 5302231115) (lf 124809335062566) (lf 5302231115) (lf 5302231115)) (node (lf 2007219) (lf 14764408858) (lf 2007219) (lf 2007219)) (lf 125353251864634)) (node (node (lf 32437539397651) (lf 126452159529018) (lf 32437539397651) (lf 32437539397651)) (node (lf 14832836805) (lf 7969660049559096819724) (lf 14832836805) (lf 14832836805)) (node (lf 3227913) (lf 1044926379994841126) (lf 3227913) (lf 3227913)) (lf 117653515976732)) (node (node (lf 3288670245) (lf 9371954915616207143002) (lf 3288670245) (lf 3288670245)) (node (lf 123710025195679) (lf 120955808776206) (lf 123710025195679) (lf 123710025195679)) (lf 3457357) (lf 86866653528094))) (node (node (node (lf 1171591) (lf 8053506100) (lf 1171591) (lf 1171591)) (node (lf 69823216672815) (lf 1022424877619511318) (lf 69823216672815) (lf 69823216672815)) (node (lf 1958115) (lf 82467130441750) (lf 1958115) (lf 1958115)) (lf 139646432673797)) (node (node (lf 14026940557) (lf 1008926169741606966) (lf 14026940557) (lf 14026940557)) (node (lf 121509793849485) (lf 124808529051704) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 90164114522144) (lf 2023543) (lf 2023543)) (lf 1035945571099918422)) (node (node (lf 34636696870935) (lf 1080987069562224716) (lf 34636696870935) (lf 34636696870935)) (node (lf 48934106587159) (lf 1044912086343434252) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293461) (lf 936856480001851440) (lf 3293461) (lf 3293461)) (lf 8321974300)) (node (node (lf 1400997) (lf 131956428701792) (lf 1400997) (lf 1400997)) (node (lf 193520556769312) (lf 7305793436785970806798) (lf 193520556769312) (lf 193520556769312)) (lf 3342681) (lf 918821193724297246))) (node (node (node (lf 1384601) (lf 8053702708) (lf 1384601) (lf 1384601)) (node (lf 1630279) (lf 15235530778) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 1044917583901753366) (lf 1941709) (lf 1941709)) (lf 918829990421299246)) (node (node (lf 10182836929063844724740) (lf 112155421147194) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12322920480632667160590) (lf 1044959921273897028) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13872496543863466164312) (lf 4161208352) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1144039658604183652)) (node (node (lf 10625756950164884619280) (lf 131956428505166) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9076770979996205891734) (lf 120955674689548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227941) (lf 999907982081310788) (lf 3227941) (lf 3227941)) (lf 117656066375708)) (node (node (lf 91277957943850287122169870) (lf 139654083887224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1859747) (lf 936830091722440724) (lf 1859747) (lf 1859747)) (lf 3408231) (lf 1080989265498505246)))) (node (node (node (node (lf 155659) (lf 1008901980485533742) (lf 155659) (lf 155659)) (node (lf 31339772796951) (lf 124804099473422) (lf 31339772796951) (lf 31339772796951)) (node (lf 66527500755045) (lf 747678905762365460) (lf 66527500755045) (lf 66527500755045)) (lf 3375485)) (node (node (lf 13758505101) (lf 131956831207476) (lf 13758505101) (lf 13758505101)) (node (lf 7047159881) (lf 1022424878559035428) (lf 7047159881) (lf 7047159881)) (node (lf 958547) (lf 14898429978) (lf 958547) (lf 958547)) (lf 3892756485)) (node (node (lf 2214797333) (lf 131956025802810) (lf 2214797333) (lf 2214797333)) (node (lf 1080987069898621072) (lf 639588116121894924) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114718431) (lf 14899970080) (lf 17114718431) (lf 17114718431)) (lf 95665565057052)) (node (node (lf 88859811120685952419553286) (lf 1080990368768245846) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 9224371956933029675210) (lf 747675606019424270) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391803) (lf 139646433460252))) (node (node (node (lf 172037) (lf 1008901982096457774) (lf 172037) (lf 172037)) (node (lf 11585104751532957909034) (lf 1022431474555158548) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 909411) (lf 122060555845652) (lf 909411) (lf 909411)) (lf 3489890311)) (node (node (lf 1140973581) (lf 1144026463994478646) (lf 1140973581) (lf 1140973581)) (node (lf 14698520779) (lf 15234220080) (lf 14698520779) (lf 14698520779)) (node (lf 2056419) (lf 14898675738) (lf 2056419) (lf 2056419)) (lf 112159112151116)) (node (node (lf 18143888236565) (lf 139654083887162) (lf 18143888236565) (lf 18143888236565)) (node (lf 16443449493) (lf 675616912067182604) (lf 16443449493) (lf 16443449493)) (node (lf 3178765) (lf 999907980068044838) (lf 3178765) (lf 3178765)) (lf 8053506076)) (node (node (lf 7046832169) (lf 131956026081370) (lf 7046832169) (lf 7046832169)) (node (lf 140202699612375) (lf 7305658328797149446158) (lf 140202699612375) (lf 140202699612375)) (lf 3490127) (lf 86869740535838))) (node (node (node (lf 79791760605869320014184452) (lf 16106602548) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 5033746499) (lf 138003474464790) (lf 5033746499) (lf 5033746499)) (node (lf 1859755) (lf 120956345647126) (lf 1859755) (lf 1859755)) (lf 86870478733342)) (node (node (lf 1812111379) (lf 131956428505142) (lf 1812111379) (lf 1812111379)) (node (lf 130306155323533) (lf 127558583386168) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147447) (lf 91263223513120) (lf 8121147447) (lf 8121147447)) (lf 1008926172224684122)) (node (node (lf 10551816850933027127310) (lf 131955086524492) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12618104419557713690646) (lf 76969974956044) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3277079) (lf 120960238354480) (lf 3277079) (lf 3277079)) (lf 112158239719452)) (node (node (lf 1941669) (lf 1144037459111116896) (lf 1941669) (lf 1941669)) (node (lf 15101321433) (lf 990900779202691086) (lf 15101321433) (lf 15101321433)) (lf 3473755) (lf 86869740732446))) (node (node (node (lf 1138699) (lf 117655797940276) (lf 1138699) (lf 1138699)) (node (lf 98531217821732469624815622) (lf 124805710135328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 972859988790198294) (lf 7449927727) (lf 7449927727)) (lf 1026916381478387758)) (node (node (lf 47832447049751) (lf 112158239719482) (lf 47832447049751) (lf 47832447049751)) (node (lf 53331750412361) (lf 124809469542470) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040507) (lf 108856349278240) (lf 1040507) (lf 1040507)) (lf 16107217020)) (node (node (lf 11208532131) (lf 126452159529038) (lf 11208532131) (lf 11208532131)) (node (lf 12691792317210438467608) (lf 122060555780108) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3309863) (lf 8560262135479863541828) (lf 3309863) (lf 3309863)) (lf 1144034160575987740)) (node (node (lf 1071952929991475342) (lf 1022398488668962828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 107598678076771388835266596) (lf 1044916484389945364) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342697) (lf 131951999549470)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95665833590830) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638307581975) (lf 1022425976594284558) (lf 34638307581975) (lf 34638307581975)) (node (lf 13282128667113555558440) (lf 972858889278455828) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473789)) (node (node (lf 81604190059559036492267526) (lf 139654083887156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15638012103) (lf 124809335046180) (lf 15638012103) (lf 15638012103)) (node (lf 974899) (lf 972868784883023898) (lf 974899) (lf 974899)) (lf 8926462006)) (node (node (lf 5972959257) (lf 131956428505146) (lf 5972959257) (lf 5972959257)) (node (lf 5839151123) (lf 666609712812425228) (lf 5839151123) (lf 5839151123)) (node (lf 1974497) (lf 90164114685988) (lf 1974497) (lf 1974497)) (lf 3892740124)) (node (node (lf 1035920284480454790) (lf 1144046261109768278) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1126021967331868874) (lf 120955808727054) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522875) (lf 1080959578684112926))) (node (node (node (lf 1220741) (lf 9371972905825460846638) (lf 1220741) (lf 1220741)) (node (lf 94905178124557991190806554) (lf 124809469132820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811051) (lf 82467533045782) (lf 811051) (lf 811051)) (lf 125353386082332)) (node (node (lf 2214731789) (lf 8053702710) (lf 2214731789) (lf 2214731789)) (node (lf 981896882577490058) (lf 124808529051696) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 120960238354458) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112159112495180)) (node (node (lf 1302559) (lf 1008918473160114252) (lf 1302559) (lf 1302559)) (node (lf 16443285653) (lf 747674506507796492) (lf 16443285653) (lf 16443285653)) (node (lf 3162383) (lf 108856349229104) (lf 3162383) (lf 3162383)) (lf 5234966556)) (node (node (lf 15637749925) (lf 1144034160576266330) (lf 15637749925) (lf 15637749925)) (node (lf 1144037465621479638) (lf 936826793187737614) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3342673) (lf 1035914782559387678))) (node (node (node (lf 1646727) (lf 963882476215304244) (lf 1646727) (lf 1646727)) (node (lf 8338874188302428700867) (lf 15234105370) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613)) (lf 131951999639582)) (node (node (lf 12013707411) (lf 131956696973366) (lf 12013707411) (lf 12013707411)) (node (lf 8117504253868195217548) (lf 15235530814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798679) (lf 1044926379994693664) (lf 7986798679) (lf 7986798679)) (lf 1026943869269082208)) (node (node (lf 122056462221454) (lf 1144026463994839116) (lf 122056462221454) (lf 122056462221454)) (node (lf 122610110881943) (lf 120955674558476) (lf 122610110881943) (lf 122610110881943)) (node (lf 3440927) (lf 120960238354488) (lf 3440927) (lf 3440927)) (lf 126450682937372)) (node (node (lf 1433647) (lf 1144046262049292388) (lf 1433647) (lf 1433647)) (node (lf 15101272273) (lf 675621310113693716) (lf 15101272273) (lf 15101272273)) (lf 3375457) (lf 1080981568916996126))) (node (node (node (lf 9597722763) (lf 1026940568519524404) (lf 9597722763) (lf 9597722763)) (node (lf 1035945575462789254) (lf 15234220064) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194343) (lf 7969876227838769135638) (lf 16175194343) (lf 16175194343)) (lf 3624304645)) (node (node (lf 84023517546408279848181766) (lf 123151745400890) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12396576851988690042896) (lf 124809469624400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056411) (lf 891820483057057824) (lf 2056411) (lf 2056411)) (lf 783713199668314140)) (node (node (lf 1351717) (lf 8322482254) (lf 1351717) (lf 1351717)) (node (lf 15101272279) (lf 7305577264003856629774) (lf 15101272279) (lf 15101272279)) (node (lf 3244337) (lf 8560262142076933308496) (lf 3244337) (lf 3244337)) (lf 123153356161052)) (node (node (lf 167129056133136) (lf 1022407284762116108) (lf 167129056133136) (lf 167129056133136)) (node (lf 9003074083391570215076) (lf 81367618813972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023) (lf 1144001175227432990)))) (node (node (node (node (lf 1204363) (lf 95665833754670) (lf 1204363) (lf 1204363)) (node (lf 93696104730988573316399126) (lf 1044959917650018318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132506789388457) (lf 120956211675156) (lf 132506789388457) (lf 132506789388457)) (lf 3383707)) (node (node (lf 96217938927759) (lf 5234966582) (lf 96217938927759) (lf 96217938927759)) (node (lf 14564335817) (lf 124805710282790) (lf 14564335817) (lf 14564335817)) (node (lf 2023669) (lf 108856349163546) (lf 2023669) (lf 2023669)) (lf 139646432886791)) (node (node (lf 14563877013) (lf 131956696973370) (lf 14563877013) (lf 14563877013)) (node (lf 1728659) (lf 666609714423037964) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 1044926379994775590) (lf 3514795) (lf 3514795)) (lf 139646432870428)) (node (node (lf 2751782949) (lf 8412724223781565628506) (lf 2751782949) (lf 2751782949)) (node (lf 15101305037) (lf 78069486583822) (lf 15101305037) (lf 15101305037)) (lf 3227973) (lf 86869472083998))) (node (node (node (lf 122887) (lf 95665834098734) (lf 122887) (lf 122887)) (node (lf 34638576082975) (lf 1022408384944848918) (lf 34638576082975) (lf 34638576082975)) (node (lf 1941731) (lf 120956345597974) (lf 1941731) (lf 1941731)) (lf 16107233308)) (node (node (lf 5436088337) (lf 131955757334582) (lf 5436088337) (lf 5436088337)) (node (lf 12249124497688531386380) (lf 127558583386160) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121131061) (lf 14899970074) (lf 8121131061) (lf 8121131061)) (lf 16107216974)) (node (node (lf 18144022421519) (lf 963882478765523020) (lf 18144022421519) (lf 18144022421519)) (node (lf 1098997070428668052) (lf 936825693675929612) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3178773) (lf 108856349278256) (lf 3178773) (lf 3178773)) (lf 125351036928028)) (node (node (lf 3959775243) (lf 1080990369439334496) (lf 3959775243) (lf 3959775243)) (node (lf 1144037465621446814) (lf 936826793187803150) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211609) (lf 1144001175226892318))) (node (node (node (lf 1646725) (lf 112158508154932) (lf 1646725) (lf 1646725)) (node (lf 11953940561512800755716) (lf 124808529051674) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175177933) (lf 82467130572822) (lf 16175177933) (lf 16175177933)) (lf 1144001175831429150)) (node (node (lf 945853788350218387) (lf 16107143222) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8707854109071898083468) (lf 1022435875822960708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783959) (lf 114354578391072) (lf 17114783959) (lf 17114783959)) (lf 131956697243748)) (node (node (lf 53328528793625) (lf 117655797940302) (lf 53328528793625) (lf 53328528793625)) (node (lf 122609976533143) (lf 747674508118507532) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244321) (lf 1044943972181000254) (lf 3244321) (lf 3244321)) (lf 139646433083420)) (node (node (lf 61026184060967) (lf 1144046262183510118) (lf 61026184060967) (lf 61026184060967)) (node (lf 811075) (lf 747678904554307604) (lf 811075) (lf 811075)) (lf 3514795) (lf 8486511167091189219358))) (node (node (node (lf 13624270987) (lf 1026943867054456884) (lf 13624270987) (lf 13624270987)) (node (lf 5436416071) (lf 124809065988128) (lf 5436416071) (lf 5436416071)) (node (lf 17114718383) (lf 91262015504410) (lf 17114718383) (lf 17114718383)) (lf 5234917383)) (node (node (lf 7895918115861830975622) (lf 8322138170) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132505178579145) (lf 1044959922616074328) (lf 132505178579145) (lf 132505178579145)) (node (lf 208915598884972) (lf 936857579513495584) (lf 208915598884972) (lf 208915598884972)) (lf 131951998779420)) (node (node (lf 11342749859) (lf 1080983771698380886) (lf 11342749859) (lf 11342749859)) (node (lf 1558312547387064394) (lf 675618011578810382) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3424565) (lf 1144039658134208540)) (node (node (lf 3959857203) (lf 1022425976460066828) (lf 3959857203) (lf 3959857203)) (node (lf 108203214755541699262988326) (lf 972858889278324756) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3252619) (lf 95665833541678))))) (node (node (node (node (node (lf 155653) (lf 95665565122606) (lf 155653) (lf 155653)) (node (lf 11363716797751741530132) (lf 1044959917515800588) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076870068535266394278) (lf 738671706910261268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506553)) (node (node (lf 9887797105876965343236) (lf 1144037459110920244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7047028805) (lf 124805575999524) (lf 7047028805) (lf 7047028805)) (node (lf 16175145169) (lf 114354578259994) (lf 16175145169) (lf 16175145169)) (lf 139646432870405)) (node (node (lf 2214797335) (lf 1144031961552699450) (lf 2214797335) (lf 2214797335)) (node (lf 1008921229187940496) (lf 5460875833932270125068) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1720444884832141374) (lf 120960238354464) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 95661404307484)) (node (node (lf 56628540203047) (lf 9371954913417183887446) (lf 56628540203047) (lf 56628540203047)) (node (lf 122610379350227) (lf 990874390923231246) (lf 122610379350227) (lf 122610379350227)) (lf 3277113) (lf 139654083887132))) (node (node (node (lf 1597603) (lf 981880384600621102) (lf 1597603) (lf 1597603)) (node (lf 66524279119897) (lf 124804502372372) (lf 66524279119897) (lf 66524279119897)) (node (lf 909421) (lf 990900779605344276) (lf 909421) (lf 909421)) (lf 3539327)) (node (node (lf 783713206245908614) (lf 1008918473160097846) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6107537483) (lf 124809469280294) (lf 6107537483) (lf 6107537483)) (node (lf 2056439) (lf 114354578505754) (lf 2056439) (lf 2056439)) (lf 16107216954)) (node (node (lf 32437539397643) (lf 1144040757645852730) (lf 32437539397643) (lf 32437539397643)) (node (lf 16443482329) (lf 990873291277369356) (lf 16443482329) (lf 16443482329)) (node (lf 3260681) (lf 936839987327385638) (lf 3260681) (lf 3260681)) (lf 119852807667740)) (node (node (lf 3825541157) (lf 1080989269525037146) (lf 3825541157) (lf 3825541157)) (node (lf 140202833862871) (lf 122055320403982) (lf 140202833862871) (lf 140202833862871)) (lf 3359055) (lf 1008893184392478750))) (node (node (node (lf 1237127) (lf 139646432886836) (lf 1237127) (lf 1237127)) (node (lf 69823216672799) (lf 1022425977131155478) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958091) (lf 82467533094934) (lf 1958091) (lf 1958091)) (lf 139646432673799)) (node (node (lf 114358941237388) (lf 131956025802806) (lf 114358941237388) (lf 114358941237388)) (node (lf 121510062301381) (lf 124809065988152) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523817079) (lf 891802890870751264) (lf 8523817079) (lf 8523817079)) (lf 131955757719638)) (node (node (lf 34636696870927) (lf 1008918474770874444) (lf 34636696870927) (lf 34636696870927)) (node (lf 48934106488855) (lf 747674506507845644) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 972885277557686320) (lf 3162391) (lf 3162391)) (lf 139646432919580)) (node (node (lf 11476967565) (lf 131956428734560) (lf 11476967565) (lf 11476967565)) (node (lf 193520556703776) (lf 999906878945787918) (lf 193520556703776) (lf 193520556703776)) (lf 3359067) (lf 1026907583170592798))) (node (node (node (lf 1646745) (lf 8322138164) (lf 1646745) (lf 1646745)) (node (lf 56630687948871) (lf 16846143514) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 936831191234314262) (lf 1957999) (lf 1957999)) (lf 95666437734446)) (node (node (lf 10182836931263069331460) (lf 1008918473160097850) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1712209) (lf 1022431477910601798) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164280) (lf 108856349229088) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1144039658738401380)) (node (node (lf 10625756950164750401552) (lf 123153356161102) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9076798001593970114710) (lf 972854491232010252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309861) (lf 7969930296323065118788) (lf 3309861) (lf 3309861)) (lf 1144031961552699420)) (node (node (lf 91277957943849737030778894) (lf 139654083887228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1876069) (lf 972858889278275604) (lf 1876069) (lf 1876069)) (lf 3424615) (lf 1080990365010149406)))) (node (node (node (node (lf 286731) (lf 1026916379263451182) (lf 286731) (lf 286731)) (node (lf 34638441930791) (lf 1022408384407977998) (lf 34638441930791) (lf 34638441930791)) (node (lf 57731273498697) (lf 747678906165018644) (lf 57731273498697) (lf 57731273498697)) (lf 3391869)) (node (node (lf 918813498284261508) (lf 1144040757645852724) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 13490512069) (lf 1022425978070679588) (lf 13490512069) (lf 13490512069)) (node (lf 958515) (lf 127550328406042) (lf 958515) (lf 958515)) (lf 8925954102)) (node (node (lf 3825410069) (lf 119855089664058) (lf 3825410069) (lf 3825410069)) (node (lf 1728595) (lf 639588117061419020) (lf 1728595) (lf 1728595)) (node (lf 1148555360443678942) (lf 127558113624096) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 95665833492508)) (node (node (lf 127005338427555) (lf 9371981935014948159574) (lf 127005338427555) (lf 127005338427555)) (node (lf 1126021967399051474) (lf 78068547010574) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3440955) (lf 783713200071098398))) (node (node (node (lf 303109) (lf 1008901982364893230) (lf 303109) (lf 303109)) (node (lf 11585104751532957909018) (lf 1022435872601735188) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 909387) (lf 1044956069761974292) (lf 909387) (lf 909387)) (lf 9060139036)) (node (node (lf 2214731791) (lf 117653516173366) (lf 2214731791) (lf 2214731791)) (node (lf 13758980235) (lf 124807723647024) (lf 13758980235) (lf 13758980235)) (node (lf 2056371) (lf 120959432949786) (lf 2056371) (lf 2056371)) (lf 1008918475643289676)) (node (node (lf 18143888236557) (lf 8322482234) (lf 18143888236557) (lf 18143888236557)) (node (lf 16443482309) (lf 7674521151578461880332) (lf 16443482309) (lf 16443482309)) (node (lf 3195149) (lf 990906278371524646) (lf 3195149) (lf 3195149)) (lf 8321941532)) (node (node (lf 7046897705) (lf 1144046261378203738) (lf 7046897705) (lf 7046897705)) (node (lf 122610245099679) (lf 990883187016384526) (lf 122610245099679) (lf 122610245099679)) (lf 3211601) (lf 1144001175226859550))) (node (node (node (lf 1187975) (lf 8053538868) (lf 1187975) (lf 1187975)) (node (lf 13356277955) (lf 124809469149206) (lf 13356277955) (lf 13356277955)) (node (lf 2056395) (lf 122055857274902) (lf 2056395) (lf 2056395)) (lf 86870478766110)) (node (node (lf 1812127763) (lf 123153356161078) (lf 1812127763) (lf 1812127763)) (node (lf 121509793800333) (lf 124807723647038) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 91263626166304) (lf 8523800679) (lf 8523800679)) (lf 131956026155098)) (node (node (lf 10551816850382935736334) (lf 131955086557260) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 122610110882003) (lf 882782497342226444) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293463) (lf 120960775290928) (lf 3293463) (lf 3293463)) (lf 112158508154908)) (node (node (lf 15906152589) (lf 1144037459111149664) (lf 15906152589) (lf 15906152589)) (node (lf 123709890961617) (lf 8560181040999756775438) (lf 123709890961617) (lf 123709890961617)) (lf 3490139) (lf 1144001175227056158))) (node (node (node (lf 1006739467) (lf 117656066375732) (lf 1006739467) (lf 1006739467)) (node (lf 963880284776317062) (lf 15234105376) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735119) (lf 120956345892886) (lf 8523735119) (lf 8523735119)) (lf 131953073365038)) (node (node (lf 84022336846697872777953286) (lf 112158508154938) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 53331750412305) (lf 1044959921408114758) (lf 53331750412305) (lf 53331750412305)) (node (lf 1007707) (lf 118753161887776) (lf 1007707) (lf 1007707)) (lf 139654083944574)) (node (node (lf 12013838499) (lf 16107110478) (lf 12013838499) (lf 12013838499)) (node (lf 12691900403601495359512) (lf 6051198666989325418510) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3457327) (lf 999913479773749318) (lf 3457327) (lf 3457327)) (lf 1026943867054456860)) (node (node (lf 130853629149326) (lf 1022399588180606988) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705812644005) (lf 738671705165398036) (lf 134705812644005) (lf 134705812644005)) (lf 3359083) (lf 1144046257351671838)))) (node (node (node (node (lf 1138821) (lf 1144009971319914542) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407855654) (lf 1022431474152505358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506789404901) (lf 120956211560468) (lf 132506789404901) (lf 132506789404901)) (lf 3506557)) (node (node (lf 81605370651179753903570950) (lf 8322482228) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 14027399365) (lf 138003474579492) (lf 14027399365) (lf 14027399365)) (node (lf 811059) (lf 120957419438106) (lf 811059) (lf 811059)) (lf 8321941509)) (node (node (lf 5973155865) (lf 123153356161082) (lf 5973155865) (lf 5973155865)) (node (lf 1761491) (lf 6051198665889813790732) (lf 1761491) (lf 1761491)) (node (lf 17047617760) (lf 1044925280483213348) (lf 17047617760) (lf 17047617760)) (lf 16106553372)) (node (node (lf 1035923583082487942) (lf 117656066654294) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101305051) (lf 122055320354830) (lf 15101305051) (lf 15101305051)) (lf 3350935) (lf 9371729702649489375262))) (node (node (node (lf 1351813) (lf 9371981913024715604014) (lf 1351813) (lf 1351813)) (node (lf 34638576148527) (lf 1044959918052671508) (lf 34638576148527) (lf 34638576148527)) (node (lf 614443) (lf 891795194289274902) (lf 614443) (lf 614443)) (lf 126452897726492)) (node (node (lf 3288473613) (lf 8322138166) (lf 3288473613) (lf 3288473613)) (node (lf 1679437) (lf 15235514416) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 122059749982234) (lf 2007157) (lf 2007157)) (lf 117656670355534)) (node (node (lf 18144022454295) (lf 112158508171340) (lf 18144022454295) (lf 18144022454295)) (node (lf 1098999269854691524) (lf 76969035382796) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3211535) (lf 114354578456624) (lf 3211535) (lf 3211535)) (lf 117653516009500)) (node (node (lf 127554691580068) (lf 1080989269927690336) (lf 127554691580068) (lf 127554691580068)) (node (lf 1008928926708973726) (lf 972855590743572494) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3424599) (lf 131951999008798))) (node (node (node (lf 1187973) (lf 1008918473160097844) (lf 1187973) (lf 1187973)) (node (lf 1613893) (lf 15234170906) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 7674593214670058078230) (lf 8389501029) (lf 8389501029)) (lf 86870479274014)) (node (node (lf 14161191059) (lf 1144039658134208566) (lf 14161191059) (lf 14161191059)) (node (lf 8707800064226900869260) (lf 127558583386174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798647) (lf 3758489632) (lf 7986798647) (lf 7986798647)) (lf 131956428808288)) (node (node (lf 14899470486) (lf 1144026463994871884) (lf 14899470486) (lf 14899470486)) (node (lf 119311441649815) (lf 122055186186252) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490079) (lf 120960775290936) (lf 3490079) (lf 3490079)) (lf 16106766364)) (node (node (lf 26941189349415) (lf 1144039658134405220) (lf 26941189349415) (lf 26941189349415)) (node (lf 1013431976714764496) (lf 675621311724306452) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408225) (lf 963857189729648670))) (node (node (node (lf 11476770955) (lf 131956025802804) (lf 11476770955) (lf 11476770955)) (node (lf 1035945575395639430) (lf 124807723647008) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 990900779739562006) (lf 16175194287) (lf 16175194287)) (lf 112159112134708)) (node (node (lf 118208171548823) (lf 126450682937402) (lf 118208171548823) (lf 118208171548823)) (node (lf 12396644407632502259728) (lf 1044959922079203408) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1711436586065756268) (lf 936856480001851424) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 86865042718748)) (node (node (lf 55528894275619) (lf 139646433427534) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564384969) (lf 7674512145478718750734) (lf 14564384969) (lf 14564384969)) (node (lf 3260721) (lf 122060556337232) (lf 3260721) (lf 3260721)) (lf 1144037459110920220)) (node (node (lf 1369121227842846736) (lf 124803965386764) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 57731273252903) (lf 81368021467156) (lf 57731273252903) (lf 57731273252903)) (lf 3359091) (lf 95661135921198)))) (node (node (node (node (lf 1335435) (lf 1144009971320078382) (lf 1335435) (lf 1335435)) (node (lf 31339772813353) (lf 124804502077460) (lf 31339772813353) (lf 31339772813353)) (node (lf 1080992019110461640) (lf 7305793440084505690132) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408255)) (node (node (lf 96217938911371) (lf 123151745237046) (lf 96217938911371) (lf 96217938911371)) (node (lf 15638143177) (lf 124805710331942) (lf 15638143177) (lf 15638143177)) (node (lf 2056437) (lf 114354578391066) (lf 2056437) (lf 2056437)) (lf 112159112134714)) (node (node (lf 118757524684948) (lf 1144039658134208570) (lf 118757524684948) (lf 118757524684948)) (node (lf 14698602707) (lf 666609714825691148) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 891803990382542886) (lf 3383707) (lf 3383707)) (lf 3892756508)) (node (node (lf 3288670247) (lf 1080987070501748826) (lf 3288670247) (lf 3288670247)) (node (lf 123160135155916) (lf 891790796242812942) (lf 123160135155916) (lf 123160135155916)) (lf 3342661) (lf 86869740519454))) (node (node (node (lf 188423) (lf 1144009971320422446) (lf 188423) (lf 188423)) (node (lf 69823216705583) (lf 124804636475414) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056429) (lf 122055857225750) (lf 2056429) (lf 2056429)) (lf 8053293063)) (node (node (lf 5436219409) (lf 117655797940278) (lf 5436219409) (lf 5436219409)) (node (lf 121510062301387) (lf 15234220088) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389566565) (lf 127558113624090) (lf 8389566565) (lf 8389566565)) (lf 8926462030)) (node (node (lf 34636831121431) (lf 9371909871923351961676) (lf 34636831121431) (lf 34636831121431)) (node (lf 1098999269451923604) (lf 972854491231764492) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3195157) (lf 114354578505776) (lf 3195157) (lf 3195157)) (lf 126450682773532)) (node (node (lf 1433771) (lf 1035951067651424352) (lf 1433771) (lf 1433771)) (node (lf 1843297) (lf 972855590743687182) (lf 1843297) (lf 1843297)) (lf 3227993) (lf 7896125284738862252062))) (node (node (node (lf 1253521) (lf 1144026463994478644) (lf 1253521) (lf 1253521)) (node (lf 13758931139) (lf 124809065988122) (lf 13758931139) (lf 13758931139)) (node (lf 1974509) (lf 82467533226006) (lf 1974509) (lf 1974509)) (lf 95666437521454)) (node (node (lf 1220629) (lf 139654083887158) (lf 1220629) (lf 1220629)) (node (lf 44535523106831) (lf 124809335308356) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 118753161773088) (lf 16577781975) (lf 16577781975)) (lf 125352379449349)) (node (node (lf 53328528777241) (lf 117656066375758) (lf 53328528777241) (lf 53328528777241)) (node (lf 135804653068439) (lf 7969741114352389636108) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277089) (lf 7674737355146901635140) (lf 3277089) (lf 3277089)) (lf 1035945568885194780)) (node (node (lf 34637904994319) (lf 1144040757646000230) (lf 34637904994319) (lf 34637904994319)) (node (lf 1876195) (lf 81367081893908) (lf 1876195) (lf 1876195)) (lf 3424613) (lf 1080987066475216926))) (node (node (node (lf 909820592747806859) (lf 1035951066443415604) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 5973286983) (lf 15235514400) (lf 5973286983) (lf 5973286983)) (node (lf 16175194345) (lf 3221487642) (lf 16175194345) (lf 16175194345)) (lf 119855693643828)) (node (node (lf 963853893275631750) (lf 1008923970718318650) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132506252353741) (lf 15235530972) (lf 132506252353741) (lf 132506252353741)) (node (lf 1711436586065756268) (lf 972886377069330464) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 86869471903772)) (node (node (lf 15369281699) (lf 9371927891819419615318) (lf 15369281699) (lf 15369281699)) (node (lf 1558312547387064346) (lf 6124994650483552600078) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3522869) (lf 131956831207452)) (node (node (lf 3959873587) (lf 1022431474018287628) (lf 3959873587) (lf 3959873587)) (node (lf 108203214782563297027211302) (lf 120956211429396) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375481) (lf 1144009971319865390))))) (node (node (node (node (node (lf 155655) (lf 95665833558062) (lf 155655) (lf 155655)) (node (lf 11363716796102272647188) (lf 1022399588314824718) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075)) (node (node (lf 9887797112474236461060) (lf 131956696973364) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 5973352521) (lf 124805576065060) (lf 5973352521) (lf 5973352521)) (node (lf 1085498367919587536) (lf 118753161642010) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 139646903238708)) (node (node (lf 3825410071) (lf 1008926169741606970) (lf 3825410071) (lf 3825410071)) (node (lf 1080978823225868432) (lf 639588115048153100) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1720444884832075838) (lf 1044949469739221024) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 95662746484764)) (node (node (lf 88858040197222780681601030) (lf 1080989269256601686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122610379350219) (lf 999881590177972238) (lf 122610379350219) (lf 122610379350219)) (lf 3309881) (lf 8322482204))) (node (node (node (lf 7158066364012550996100) (lf 9371927869829187059758) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11511025036863824265240) (lf 1022424877485293588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 893003) (lf 990906277163565076) (lf 893003) (lf 893003)) (lf 86863432089607)) (node (node (lf 783713206178758790) (lf 131955086164022) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6107553867) (lf 1044959919260631078) (lf 6107553867) (lf 6107553867)) (node (lf 2023651) (lf 118753161887770) (lf 2023651) (lf 2023651)) (lf 8926494778)) (node (node (lf 50031738724379) (lf 16107110458) (lf 50031738724379) (lf 50031738724379)) (node (lf 14832836757) (lf 999880490532110348) (lf 14832836757) (lf 14832836757)) (node (lf 3293449) (lf 120957419634726) (lf 3293449) (lf 3293449)) (lf 123151745204252)) (node (node (lf 7046766629) (lf 9371972930014716657754) (lf 7046766629) (lf 7046766629)) (node (lf 123710025162911) (lf 7305649321597894688782) (lf 123710025162911) (lf 123710025162911)) (lf 3408207) (lf 131951998976030))) (node (node (node (lf 1368199) (lf 123151745237044) (lf 1368199) (lf 1368199)) (node (lf 69823216607263) (lf 1022435872735952918) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958059) (lf 891795194289324054) (lf 1958059) (lf 1958059)) (lf 139647037456412)) (node (node (lf 1204243) (lf 1144034160575987766) (lf 1204243) (lf 1204243)) (node (lf 114912724033677) (lf 15235514424) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 120957285204000) (lf 8121147495) (lf 8121147495)) (lf 117656670634070)) (node (node (lf 34636696838159) (lf 9371954907919625748556) (lf 34636696838159) (lf 34636696838159)) (node (lf 12618104419557713788998) (lf 76969035431948) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211543) (lf 1044942872669356080) (lf 3211543) (lf 3211543)) (lf 963882476215304220)) (node (node (lf 1400973) (lf 1144046261780856928) (lf 1400973) (lf 1400973)) (node (lf 15101321437) (lf 8560172033800502018062) (lf 15101321437) (lf 15101321437)) (lf 3391835) (lf 131951999172638))) (node (node (node (lf 1646761) (lf 139646433083444) (lf 1646761) (lf 1646761)) (node (lf 98530627489893313900199942) (lf 127558583386138) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 972859988790149142) (lf 8523735143) (lf 8523735143)) (lf 981880385204600878)) (node (node (lf 83572884127876) (lf 1035940071326974010) (lf 83572884127876) (lf 83572884127876)) (node (lf 44535523156041) (lf 1022435875957178438) (lf 44535523156041) (lf 44535523156041)) (node (lf 13872496543863466033208) (lf 118753161838624) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 126451891093509)) (node (node (lf 1335331) (lf 1144037459110920270) (lf 1335331) (lf 1335331)) (node (lf 1777753) (lf 120955674755084) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 999913479639531588) (lf 3227943) (lf 3227943)) (lf 131956025802780)) (node (node (lf 131403384938639) (lf 139646433460344) (lf 131403384938639) (lf 131403384938639)) (node (lf 57731139018789) (lf 120956211380244) (lf 57731139018789) (lf 57731139018789)) (lf 3457383) (lf 1035914783767707678)))) (node (node (node (node (lf 286739) (lf 1035923578652409902) (lf 286739) (lf 286739)) (node (lf 34638441930775) (lf 124804099604494) (lf 34638441930775) (lf 34638441930775)) (node (lf 66527500754985) (lf 7674593213570546450452) (lf 66527500754985) (lf 66527500754985)) (lf 3416479)) (node (node (lf 1171471) (lf 16107110452) (lf 1171471) (lf 1171471)) (node (lf 14027399367) (lf 936838889090973732) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 91263223513114) (lf 974947) (lf 974947)) (lf 5234933767)) (node (node (lf 5972893717) (lf 1026943867054456890) (lf 5972893717) (lf 5972893717)) (node (lf 6107619411) (lf 999877191997177868) (lf 6107619411) (lf 6107619411)) (node (lf 2089201) (lf 90163711967268) (lf 2089201) (lf 2089201)) (lf 1144009971319816220)) (node (node (lf 783718705347707014) (lf 131955757613142) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1126021967399051466) (lf 78069486534670) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473723) (lf 783713200205316126))) (node (node (node (lf 565253) (lf 9371954891426951331886) (lf 565253) (lf 565253)) (node (lf 11585104751532957843482) (lf 124809334915092) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 909355) (lf 82465519779862) (lf 909355) (lf 909355)) (lf 9060171804)) (node (node (lf 3288473615) (lf 123151745400886) (lf 3288473615) (lf 3288473615)) (node (lf 14698504387) (lf 124807857881136) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 120959567183898) (lf 1859795) (lf 1859795)) (lf 1026932874152804428)) (node (node (lf 15944730714125) (lf 139646433427514) (lf 15944730714125) (lf 15944730714125)) (node (lf 14832672917) (lf 7969669056758351577100) (lf 14832672917) (lf 14832672917)) (node (lf 3244301) (lf 990910676418101286) (lf 3244301) (lf 3244301)) (lf 139646432886812)) (node (node (lf 11342766245) (lf 119855089909850) (lf 11342766245) (lf 11342766245)) (node (lf 140202699612319) (lf 78069084061710) (lf 140202699612319) (lf 140202699612319)) (lf 3244369) (lf 86866653560862))) (node (node (node (lf 1253511) (lf 139646432919604) (lf 1253511) (lf 1253511)) (node (lf 13624713411) (lf 1044959918186889238) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 7231862349700968775702) (lf 1663147) (lf 1663147)) (lf 1026907583170199557)) (node (node (lf 3422740499) (lf 123153624596534) (lf 3422740499) (lf 3422740499)) (node (lf 130305886822541) (lf 124807857881150) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 972868784883023904) (lf 8523800663) (lf 8523800663)) (lf 119855693889626)) (node (node (lf 122606218043535) (lf 1144046260438679628) (lf 122606218043535) (lf 122606218043535)) (node (lf 122610110881991) (lf 936825693675978764) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 114354578505784) (lf 3326231) (lf 3326231)) (lf 1144026463994478620)) (node (node (lf 1941645) (lf 9371981942711529554020) (lf 1941645) (lf 1941645)) (node (lf 15101305049) (lf 990906276760911886) (lf 15101305049) (lf 15101305049)) (lf 3539291) (lf 8265105202209998159902))) (node (node (node (lf 1812045835) (lf 1144031961552699444) (lf 1812045835) (lf 1812045835)) (node (lf 1035937878814244998) (lf 16844718112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735087) (lf 122055857520662) (lf 8523735087) (lf 8523735087)) (lf 95666438111278)) (node (node (lf 84023517438318590189256710) (lf 1144026463994478650) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 53331750395977) (lf 1022435876628267088) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 14764458016) (lf 1007675) (lf 1007675)) (lf 8926494840)) (node (node (lf 11476983971) (lf 16107143246) (lf 11476983971) (lf 11476983971)) (node (lf 103972048137830297584074776) (lf 6124985643284297842702) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178801) (lf 8560262136579375169606) (lf 3178801) (lf 3178801)) (lf 1035951066443415580)) (node (node (lf 1369121227842846736) (lf 124803965206540) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9003074085041039229124) (lf 747678904554356756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457387) (lf 86869741076510)))) (node (node (node (node (lf 1335429) (lf 918829989817319470) (lf 1335429) (lf 1335429)) (node (lf 93696104730989123407855638) (lf 1022435872199081998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 128108608659657) (lf 972858889278521364) (lf 128108608659657) (lf 128108608659657)) (lf 3539325)) (node (node (lf 81605370723237347941498886) (lf 139646433427508) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 14564270277) (lf 1044959919126413348) (lf 14564270277) (lf 14564270277)) (node (lf 679987) (lf 3758489626) (lf 679987) (lf 679987)) (lf 139646432886789)) (node (node (lf 10268893333) (lf 123153624596538) (lf 10268893333) (lf 10268893333)) (node (lf 1794259) (lf 6124985642184786214924) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 91263223595046) (lf 3195139) (lf 3195139)) (lf 8053489692)) (node (node (lf 1035923583015338118) (lf 1144031961552978006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709890977997) (lf 747675606019473422) (lf 123709890977997) (lf 123709890977997)) (lf 3547567) (lf 86865042898974))) (node (node (node (lf 1613957) (lf 131953073258542) (lf 1613957) (lf 1613957)) (node (lf 34638576148511) (lf 124804636295190) (lf 34638576148511) (lf 34638576148511)) (node (lf 109412288176133264657432618) (lf 936831191234068502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 16106356741)) (node (node (lf 5435957261) (lf 139646433083446) (lf 5435957261) (lf 5435957261)) (node (lf 44535388921869) (lf 16846127152) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389599349) (lf 1044949469739221018) (lf 8389599349) (lf 8389599349)) (lf 119855693643854)) (node (node (lf 18144022454287) (lf 8265105227498765598796) (lf 18144022454287) (lf 18144022454287)) (node (lf 990910679371776148) (lf 76969572253708) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3244303) (lf 127550328602672) (lf 3244303) (lf 3244303)) (lf 119852807700508)) (node (node (lf 1400875) (lf 1026943868396666976) (lf 1400875) (lf 1400875)) (node (lf 9371954918371161194654) (lf 120955808907278) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3473751) (lf 86869472133150))) (node (node (node (lf 1253509) (lf 131955086164020) (lf 1253509) (lf 1253509)) (node (lf 11953832472922519257092) (lf 15234220058) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389501005) (lf 7969741119849947774998) (lf 8389501005) (lf 8389501005)) (lf 86869740339205)) (node (node (lf 12013723795) (lf 1144040757645852726) (lf 12013723795) (lf 12013723795)) (node (lf 8707854109071898132620) (lf 1022425980218163268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986667575) (lf 4161142816) (lf 7986667575) (lf 7986667575)) (lf 123153624596485)) (node (node (lf 14899470478) (lf 1008923970718318670) (lf 14899470478) (lf 14899470478)) (node (lf 122609976631495) (lf 1044912086343483404) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522847) (lf 972885277557686334) (lf 3522847) (lf 3522847)) (lf 8053702684)) (node (node (lf 34637904994343) (lf 131956831354982) (lf 34637904994343) (lf 34637904994343)) (node (lf 827491) (lf 990874391325884436) (lf 827491) (lf 827491)) (lf 3440993) (lf 1080983767940284446))) (node (node (node (lf 13624254603) (lf 119854821228596) (lf 13624254603) (lf 13624254603)) (node (lf 1646665) (lf 124807857881120) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 990906277297782806) (lf 17114718439) (lf 17114718439)) (lf 5234917381)) (node (node (lf 118208171532435) (lf 16106766394) (lf 118208171532435) (lf 118208171532435)) (node (lf 12396644407632368042000) (lf 124809335472216) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1711436586065756268) (lf 972885277557686304) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 918821190502694940)) (node (node (lf 10773132748219717271556) (lf 139646433460302) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564384921) (lf 990873291411587086) (lf 14564384921) (lf 14564384921)) (node (lf 3309873) (lf 122060556402776) (lf 3309873) (lf 3309873)) (lf 131956696973340)) (node (node (lf 167129056083984) (lf 124803965452300) (lf 167129056083984) (lf 167129056083984)) (node (lf 108203214782563847118798918) (lf 891794094777696276) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424627) (lf 95661404356654)))) (node (node (node (node (lf 1597579) (lf 8265105211006091182126) (lf 1597579) (lf 1597579)) (node (lf 31339772813337) (lf 124804502126612) (lf 31339772813337) (lf 31339772813337)) (node (lf 1080992019110461608) (lf 7674728321559367811092) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3441023)) (node (node (lf 6420178585566483398790) (lf 8053538870) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8560262142083443769540) (lf 1022424878693253158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007267) (lf 118753161773082) (lf 2007267) (lf 2007267)) (lf 8926117946)) (node (node (lf 32437673631771) (lf 131956831207482) (lf 32437673631771) (lf 32437673631771)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 936839987327336486) (lf 3178761) (lf 3178761)) (lf 112155286749212)) (node (node (lf 3825541159) (lf 1008926171352268890) (lf 3825541159) (lf 3825541159)) (node (lf 123710025195735) (lf 936826793187606542) (lf 123710025195735) (lf 123710025195735)) (lf 3162439) (lf 1144001175226843166))) (node (node (node (lf 319495) (lf 1144009971320455214) (lf 319495) (lf 319495)) (node (lf 69823216705567) (lf 124804636540950) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941707) (lf 747680004065984534) (lf 1941707) (lf 1941707)) (lf 9060679708)) (node (node (lf 9731956877) (lf 117656066375734) (lf 9731956877) (lf 9731956877)) (node (lf 114912724082829) (lf 124807723647032) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566517) (lf 90163174998048) (lf 8389566517) (lf 8389566517)) (lf 1008923973201428566)) (node (node (lf 34636831121423) (lf 1080983771027292236) (lf 34636831121423) (lf 34636831121423)) (node (lf 1098999269854576788) (lf 120955674509324) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3227925) (lf 14764458032) (lf 3227925) (lf 3227925)) (lf 16106602524)) (node (node (lf 1400995) (lf 1035951067919859808) (lf 1400995) (lf 1400995)) (node (lf 53332287299617) (lf 120955809021966) (lf 53332287299617) (lf 53332287299617)) (lf 3277145) (lf 8265060166213724373022))) (node (node (node (lf 1384593) (lf 117653516173364) (lf 1384593) (lf 1384593)) (node (lf 15369609413) (lf 15235514394) (lf 15369609413) (lf 15369609413)) (node (lf 15906676941) (lf 936831191234248726) (lf 15906676941) (lf 15906676941)) (lf 95661135872005)) (node (node (lf 83417800140907063963435012) (lf 139646433427510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12322920481182758551622) (lf 138003474841668) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139654554501334) (lf 14764343328) (lf 139654554501334) (lf 139654554501334)) (lf 125353252028516)) (node (node (lf 53328528777233) (lf 1144031961552699470) (lf 53328528777233) (lf 53328528777233)) (node (lf 9076798002144061571270) (lf 936825693676109836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293473) (lf 7969885260326791331908) (lf 3293473) (lf 3293473)) (lf 131955757334556)) (node (node (lf 34637770743823) (lf 1144040757646032998) (lf 34637770743823) (lf 34637770743823)) (node (lf 1892579) (lf 81367618764820) (lf 1892579) (lf 1892579)) (lf 3457381) (lf 1008893186271871006))) (node (node (node (lf 1155085) (lf 131956428505140) (lf 1155085) (lf 1155085)) (node (lf 7047028807) (lf 16846127136) (lf 7047028807) (lf 7047028807)) (node (lf 16175194321) (lf 3758358554) (lf 16175194321) (lf 16175194321)) (lf 125353251864628)) (node (node (lf 963857191877664902) (lf 1035945568885194810) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 123709085556881) (lf 127558584336488) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 120959567183904) (lf 2089087) (lf 2089087)) (lf 86869740339228)) (node (node (lf 15369314469) (lf 8412724221582542372950) (lf 15369314469) (lf 15369314469)) (node (lf 1558312547386998810) (lf 675618012652552206) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3408183) (lf 126451891093532)) (node (node (lf 12013813906) (lf 1022435872064864268) (lf 12013813906) (lf 12013813906)) (node (lf 128108608413863) (lf 122055723057172) (lf 128108608413863) (lf 128108608413863)) (lf 3408249) (lf 95662746550318))))) (node (node (node (node (node (lf 286727) (lf 1144009971319881774) (lf 286727) (lf 286727)) (node (lf 34638441930803) (lf 124804099424270) (lf 34638441930803) (lf 34638441930803)) (node (lf 1908841) (lf 990882087907393556) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 13758472331) (lf 1144039658134208564) (lf 13758472331) (lf 13758472331)) (node (lf 7047094345) (lf 124805576114212) (lf 7047094345) (lf 7047094345)) (node (lf 974965) (lf 14764212250) (lf 974965) (lf 974965)) (lf 139646432870407)) (node (node (lf 5972893719) (lf 1035947767908483130) (lf 5972893719) (lf 5972893719)) (node (lf 1080987069898653840) (lf 6124958620587021942796) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783967) (lf 120960775290912) (lf 17114783967) (lf 17114783967)) (lf 131953072652316)) (node (node (lf 88859811084653856798556166) (lf 9371972927815693402198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 122610245066955) (lf 78067473268750) (lf 122610245066955) (lf 122610245066955)) (lf 3359035) (lf 139646433427484))) (node (node (node (lf 106501) (lf 1080987067548958766) (lf 106501) (lf 106501)) (node (lf 11511308765289750265880) (lf 1022425976996937748) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 892971) (lf 990910675210141716) (lf 892971) (lf 892971)) (lf 95666437472284)) (node (node (lf 1187857) (lf 112158508154934) (lf 1187857) (lf 1187857)) (node (lf 13758980291) (lf 15234170928) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 14764458010) (lf 2023635) (lf 2023635)) (lf 139646903238714)) (node (node (lf 50031738740763) (lf 16107143226) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564237461) (lf 8559955859918876213260) (lf 14564237461) (lf 14564237461)) (node (lf 3326217) (lf 122056931262502) (lf 3326217) (lf 3326217)) (lf 16106569756)) (node (node (lf 3825606697) (lf 131956026048602) (lf 3825606697) (lf 3825606697)) (node (lf 140202833862815) (lf 747675607227482126) (lf 140202833862815) (lf 140202833862815)) (lf 3457359) (lf 86869472100382))) (node (node (node (lf 1630343) (lf 126450682773556) (lf 1630343) (lf 1630343)) (node (lf 4765294659) (lf 124809334931478) (lf 4765294659) (lf 4765294659)) (node (lf 1859787) (lf 972859988789952534) (lf 1859787) (lf 1859787)) (lf 783713205506916382)) (node (node (lf 1543675923) (lf 1035951066443415606) (lf 1543675923) (lf 1543675923)) (node (lf 121510062301325) (lf 16846127160) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147479) (lf 91262686642208) (lf 8121147479) (lf 8121147479)) (lf 117656804851798)) (node (node (lf 10551816850933027127318) (lf 1080990368097157196) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12618104419557713788950) (lf 76969572302860) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227927) (lf 1044943972181000240) (lf 3227927) (lf 3227927)) (lf 131955086163996)) (node (node (lf 1351821) (lf 123153624793184) (lf 1351821) (lf 1351821)) (node (lf 123710025179345) (lf 7969885230639977381902) (lf 123710025179345) (lf 123710025179345)) (lf 3440987) (lf 86869472296990))) (node (node (node (lf 7379454317793767374980) (lf 131955757334580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 98531217785703672605851654) (lf 124805575901216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 936831191234363414) (lf 7449927759) (lf 7449927759)) (lf 1008901982968873006)) (node (node (lf 1237015) (lf 131955086164026) (lf 1237015) (lf 1237015)) (node (lf 53331750412365) (lf 124809335324742) (lf 53331750412365) (lf 53331750412365)) (node (lf 1024123) (lf 14764408864) (lf 1024123) (lf 1024123)) (lf 126451891093511)) (node (node (lf 2617548835) (lf 1144039658134208590) (lf 2617548835) (lf 2617548835)) (node (lf 66526963769431) (lf 120955674804236) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 8560226106682844512324) (lf 3260711) (lf 3260711)) (lf 119854821228572)) (node (node (lf 130853629149350) (lf 124807724097604) (lf 130853629149350) (lf 130853629149350)) (node (lf 107598678076773038304280644) (lf 122055723008020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506535) (lf 131951999516702)))) (node (node (node (node (lf 548899) (lf 95665565155374) (lf 548899) (lf 548899)) (node (lf 31339772698647) (lf 1022424877082640398) (lf 31339772698647) (lf 31339772698647)) (node (lf 66527500738633) (lf 891794094777827348) (lf 66527500738633) (lf 66527500738633)) (lf 3441021)) (node (node (lf 43433863667727) (lf 16107143220) (lf 43433863667727) (lf 43433863667727)) (node (lf 14564270279) (lf 1022431475628900388) (lf 14564270279) (lf 14564270279)) (node (lf 974931) (lf 91263626166298) (lf 974931) (lf 974931)) (lf 16107216950)) (node (node (lf 3825475609) (lf 1035951066443415610) (lf 3825475609) (lf 3825475609)) (node (lf 5839151171) (lf 5534689831825006821388) (lf 5839151171) (lf 5839151171)) (node (lf 2089185) (lf 1044925280483147812) (lf 2089185) (lf 2089185)) (lf 3624304668)) (node (node (lf 8486285992611741450374) (lf 131955757645910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1126020867820241098) (lf 972855590743392270) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3506491) (lf 8264925058224903012382))) (node (node (node (lf 1155205) (lf 1026916380605972526) (lf 1155205) (lf 1155205)) (node (lf 11585104749883086422042) (lf 138003474448404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811083) (lf 82466593521686) (lf 811083) (lf 811083)) (lf 117656804573212)) (node (node (lf 5435957263) (lf 16106766390) (lf 5435957263) (lf 5435957263)) (node (lf 14698504331) (lf 114355853721648) (lf 14698504331) (lf 14698504331)) (node (lf 1859763) (lf 1044943972181000218) (lf 1859763) (lf 1859763)) (lf 131955086630988)) (node (node (lf 18143888187405) (lf 139646433460282) (lf 18143888187405) (lf 18143888187405)) (node (lf 16443482261) (lf 990874390789013516) (lf 16443482261) (lf 16443482261)) (node (lf 3260685) (lf 107756703383600) (lf 3260685) (lf 3260685)) (lf 112155286781980)) (node (node (lf 15637749927) (lf 1144034160576233562) (lf 15637749927) (lf 15637749927)) (node (lf 140202699579551) (lf 78069486714894) (lf 140202699579551) (lf 140202699579551)) (lf 3260753) (lf 1008893184392511518))) (node (node (node (lf 1384583) (lf 112155421147188) (lf 1384583) (lf 1384583)) (node (lf 13624729795) (lf 15233974298) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023323630321834) (lf 747680005273993238) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 131951999623198)) (node (node (lf 10134659219) (lf 1144037459110920246) (lf 10134659219) (lf 10134659219)) (node (lf 8707854109071898132676) (lf 124808529051710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800631) (lf 120957419438112) (lf 8523800631) (lf 8523800631)) (lf 1026943867054456837)) (node (node (lf 10671538318) (lf 112158508515404) (lf 10671538318) (lf 10671538318)) (node (lf 135804653084887) (lf 972854491231813644) (lf 135804653084887) (lf 135804653084887)) (node (lf 3408159) (lf 972885277557686328) (lf 3408159) (lf 3408159)) (lf 125351037091868)) (node (node (lf 129753781928076) (lf 131956697170020) (lf 129753781928076) (lf 129753781928076)) (node (lf 15101305041) (lf 990910674807488526) (lf 15101305041) (lf 15101305041)) (lf 3318163) (lf 8412679154799943008286))) (node (node (node (lf 1812062219) (lf 1008926169741606964) (lf 1812062219) (lf 1812062219)) (node (lf 8486466154191170060422) (lf 15234170912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 7305793441184017317910) (lf 7449731119) (lf 7449731119)) (lf 1144009971790233646)) (node (node (lf 84023517546404981246148614) (lf 117653516173370) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 53331750395921) (lf 124809335406672) (lf 53331750395921) (lf 53331750395921)) (node (lf 2089211) (lf 14898675744) (lf 2089211) (lf 2089211)) (lf 139646903238780)) (node (node (lf 12013854883) (lf 139654083887182) (lf 12013854883) (lf 12013854883)) (node (lf 12691900407449987383320) (lf 666610814337318926) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211569) (lf 999917878491414608) (lf 3211569) (lf 3211569)) (lf 131956428505116)) (node (node (lf 167129056133160) (lf 124803965255692) (lf 167129056133160) (lf 167129056133160)) (node (lf 9003074085041039229092) (lf 81367081943060) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3285391) (lf 1144001175227400222)))) (node (node (node (node (lf 1597573) (lf 1008901980485697582) (lf 1597573) (lf 1597573)) (node (lf 93696104703966975552176150) (lf 124809334865934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506789388489) (lf 120956211626004) (lf 132506789388489) (lf 132506789388489)) (lf 3359103)) (node (node (lf 81605370723245044590043142) (lf 139646433460276) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 15638012101) (lf 124805710217254) (lf 15638012101) (lf 15638012101)) (node (lf 111830139851395718072385586) (lf 4161142810) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139646903238710)) (node (node (lf 14563877015) (lf 1144037459110920250) (lf 14563877015) (lf 14563877015)) (node (lf 1728707) (lf 666609713886167052) (lf 1728707) (lf 1728707)) (node (lf 3416479) (lf 120957419520038) (lf 3416479) (lf 3416479)) (lf 8321925148)) (node (node (lf 1384489) (lf 1144031961553010774) (lf 1384489) (lf 1384489)) (node (lf 14832853197) (lf 78068547059726) (lf 14832853197) (lf 14832853197)) (lf 3195205) (lf 131951998959646))) (node (node (node (lf 1105927) (lf 131953073291310) (lf 1105927) (lf 1105927)) (node (lf 69823216705591) (lf 124804636344342) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958125) (lf 972859988789903382) (lf 1958125) (lf 1958125)) (lf 16106356743)) (node (node (lf 3288604689) (lf 1008923970718318646) (lf 3288604689) (lf 3288604689)) (node (lf 44535388872717) (lf 15235530800) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121131109) (lf 120960775290906) (lf 8121131109) (lf 8121131109)) (lf 123154228576334)) (node (node (lf 34636831121435) (lf 1080981572004003916) (lf 34636831121435) (lf 34636831121435)) (node (lf 1098999269854691476) (lf 76969974906892) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3326223) (lf 107756703432752) (lf 3326223) (lf 3326223)) (lf 123151745237020)) (node (node (lf 3959808043) (lf 9371972933313251541088) (lf 3959808043) (lf 3959808043)) (node (lf 1144037465621479582) (lf 891790796243009550) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178841) (lf 86869740568606))) (node (node (node (lf 1384581) (lf 112158239719476) (lf 1384581) (lf 1384581)) (node (lf 97926681079912863791333380) (lf 124807723647002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177957) (lf 8560036930209727168534) (lf 16175177957) (lf 16175177957)) (lf 1144001175697211422)) (node (node (lf 14161207443) (lf 16107110454) (lf 14161207443) (lf 14161207443)) (node (lf 8707854107422429315212) (lf 1022431477776384068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783975) (lf 108856349163552) (lf 17114783975) (lf 17114783975)) (lf 1144037459110920199)) (node (node (lf 53328528793629) (lf 131955757334606) (lf 53328528793629) (lf 53328528793629)) (node (lf 135804653068487) (lf 7231862344203410636812) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 122059078811710) (lf 3211553) (lf 3211553)) (lf 8322138140)) (node (node (lf 26941189316623) (lf 131956831387750) (lf 26941189316623) (lf 26941189316623)) (node (lf 843875) (lf 81366008152084) (lf 843875) (lf 843875)) (lf 3490145) (lf 8412724190796216795166))) (node (node (node (lf 11476787339) (lf 119855089664052) (lf 11476787339) (lf 11476787339)) (node (lf 4899528773) (lf 124808529051680) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 990910675344359446) (lf 16040911023) (lf 16040911023)) (lf 8926117940)) (node (node (lf 711652314142883974) (lf 8053702714) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 123709085556937) (lf 124809469689944) (lf 123709085556937) (lf 123709085556937)) (node (lf 208915598884980) (lf 1044942872669356064) (lf 208915598884980) (lf 208915598884980)) (lf 86866653331484)) (node (node (lf 10773348921001831055364) (lf 8265123247394833252438) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1008925627905540248) (lf 675618011176157198) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326257) (lf 125352379449372)) (node (node (lf 3691421747) (lf 1022424876948422668) (lf 3691421747) (lf 3691421747)) (node (lf 108203214782563847118798886) (lf 936830091722489876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539315) (lf 1008901980485484590)))) (node (node (node (node (lf 1335443) (lf 9371909855430677545006) (lf 1335443) (lf 1335443)) (node (lf 66524279136309) (lf 124804502257684) (lf 66524279136309) (lf 66524279136309)) (node (lf 1049465172316979368) (lf 7674737328758622568468) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473791)) (node (node (lf 711647915559436422) (lf 8321974326) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 14764343322) (lf 2007251) (lf 2007251)) (lf 119855693643834)) (node (node (lf 50029859676187) (lf 126451891093562) (lf 50029859676187) (lf 50029859676187)) (node (lf 14564352149) (lf 7674512144379207122956) (lf 14564352149) (lf 14564352149)) (node (lf 3211529) (lf 972868784883171366) (lf 3211529) (lf 3211529)) (lf 5234933788)) (node (node (lf 7046766631) (lf 1008926171620704346) (lf 7046766631) (lf 7046766631)) (node (lf 140202833862875) (lf 972855590743441422) (lf 140202833862875) (lf 140202833862875)) (lf 3342663) (lf 86865311350814))) (node (node (node (lf 581639) (lf 123151745204276) (lf 581639) (lf 581639)) (node (lf 34638307647519) (lf 124804636590102) (lf 34638307647519) (lf 34638307647519)) (node (lf 1941675) (lf 82466593570838) (lf 1941675) (lf 1941675)) (lf 9060712476)) (node (node (lf 14026940559) (lf 1144031961552699446) (lf 14026940559) (lf 14026940559)) (node (lf 112713566560397) (lf 124807857881144) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 90163711868960) (lf 2007269) (lf 2007269)) (lf 1026938371845161046)) (node (node (lf 17044242358287) (lf 8412724216084984234060) (lf 17044242358287) (lf 17044242358287)) (node (lf 1761367) (lf 122055186137100) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 891820483057057840) (lf 3277077) (lf 3277077)) (lf 8053538844)) (node (node (lf 1400971) (lf 9371981940512506298464) (lf 1400971) (lf 1400971)) (node (lf 193520556769360) (lf 122055320649742) (lf 193520556769360) (lf 193520556769360)) (lf 3293529) (lf 1080976071358775326))) (node (node (node (lf 1646737) (lf 16106766388) (lf 1646737) (lf 1646737)) (node (lf 8412634141899923931268) (lf 16846127130) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941733) (lf 972859988790083606) (lf 1941733) (lf 1941733)) (lf 95666437570606)) (node (node (lf 10182728842672787832836) (lf 139646433460278) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12322920481182758551566) (lf 124809469526084) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66527500640313) (lf 127550328537120) (lf 66527500640313) (lf 66527500640313)) (lf 125352379449351)) (node (node (lf 10625473221738958618640) (lf 1008926169741606990) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 9076798002144061571222) (lf 972854491231944716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195173) (lf 990900782826569796) (lf 3195173) (lf 3195173)) (lf 117655797940252)) (node (node (lf 34637770711055) (lf 16107143288) (lf 34637770711055) (lf 34637770711055)) (node (lf 1859779) (lf 81368021418004) (lf 1859779) (lf 1859779)) (lf 3359079) (lf 9371954882630858309662))) (node (node (node (lf 9887580933094851559428) (lf 123153356161076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 5436416069) (lf 15235530784) (lf 5436416069) (lf 5436416069)) (node (lf 16175177961) (lf 4161011738) (lf 16175177961) (lf 16175177961)) (lf 16107216948)) (node (node (lf 1253401) (lf 131955757334586) (lf 1253401) (lf 1253401)) (node (lf 132505178579089) (lf 138004280344680) (lf 132505178579089) (lf 132505178579089)) (node (lf 1720444884832141422) (lf 1044943972181000224) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 1144001175226662940)) (node (node (lf 1026913085091496068) (lf 1080987070233313366) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12765696388194831515674) (lf 675618013592076302) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424567) (lf 16107110428)) (node (node (lf 31339638464533) (lf 124809334849548) (lf 31339638464533) (lf 31339638464533)) (node (lf 131407143297191) (lf 1044916484389994516) (lf 131407143297191) (lf 131407143297191)) (lf 3424633) (lf 1008901980485500974))))))
set_option maxRecDepth 524288 in
private def p18410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x165e2c9859e8aeb173c2ba45698b9e15a22b1c5cf0ac5004630380108a4f181c2cb44978bee125a292c5f3092d012629380488a3f1494024451d8a3e012228ac51d0091004628a80108b2316442ca86231b81171611e812704561254274822d086612442168dc10c3618342e2837e9b1f13a46c7422989da08a2118c4ed046108ae276822a845f13b411744f989ce13e26bbc4e71aed0df6275837c86f313ac1bc437b89d60dea1bfc4eb06fd0fa61ea83e8849f011c1274079808201e26ffc3dd1bfd0bee22c82fa9c4706ec6f94db1808e36c2710c46b1b89371e2788dc69b5b13c46d6418d808a06320c7c045031d06460228190832b01140ca426f808e09ba139c04704e509b6023826c84d7011c1354271808e09c2285c4ef0a15064e0228192871b13c41c6438b89e20e2a1c8c4f107210e262788388871f13c41c7408b805e022a128c3df04a1039601880e48143010405040a580820292202c3dd080903e602180f881f7010c07d40fd808603f2051c04101450276020809c813f010404f40f7808603da1f7c3db07dd100e1ee840288030f74200417f806605fa12fc03504bd0fc61ed83f09c33010470c4e1589ce38526f1c4f11bc5381e22d8e069bd313c46f44dd5808a375270fc1570e4d2ca65948bd1025a30b270ec4b101b2386e224844700f6372270cc0bf00f1093e127826c80f301e404f4e17808201140f44e1589d613a44d84e1387c211240bf81ce9c230a8417382de9c1f04a40978b3c9c1b321c624813f1741375e2c885951bad161e27385868d2f08ec11986969c170f5c23484d303060fda6bec4bb08a636e217dc02f006a0bec16c4c8d825a293a63ccc7b17de04b45a244f789ce13da5f6c1b71af92d0e63c8b43025a2fb2604cc8d181204a46644d9d861a0dea2d3c5f10b4d161e6ce85869c1313b40db82330451375e3118dd69c0f00bc0198e058376073a6c9cd93092d380e7018048810b012470180849bff11c420145dd8be217722d7c2f302c216bc2f7855a8a4317e429080488dc71b8c024455f8092157c0ba45db8bb61804307460582c237fc1b645438c0a150a2dcc5b90a77181c29d4e038a56147a700c55902c537e606380ec913f227c6fc88de8aff18042bf45f58c0217d424b45bb8bf216ea298c6050a6137fe2dd85f90ab137f611988de8b6b13441a285b507e914ae303852a9bf708dc6fcc23b1009157e2af851e9bef0dbc291c0490a4616f2371c5210bf216b22b0c5f90ac11b8637086e300cd37ce23981ea870304140898346867b08b46f98380866b0cd424f833c9beb055c1e14df38b2216542e64df189da08dc2eb4de789aa379a2d9c6010b6516a62ec85a89b2b13b40928d949bdf16542c845e58be217926dec4ed046e36f26f6cd910c11376e276812706f937666ec88948b47182430c85a29b7f0f5c6df48419bb621026f5c4cb08ca13fa420c4e9108137a622384ad071d379e07482189bcb098c1fa4de385520c541cb838e9bc30c341bc4ddf8ab6377629180488b0317e42c04dc3836210822c2c5cf0b09182e18683468bdb0ff420f44358bda10d228bc5170c15366627582a308aa370a2e1c6190b85141627485049083175c4204d8f88d6141230bcd8f0b45175e26785028a37139c30b861b0a36145c30485c51b31146628c85d69bb7090c4204dd98a1a223218bc31706320092280c46d09d2133c12085009baf13a426584650a010fee1eb83fa9bab0f741f0818e8bd7146c2f5843489f713ec6e9c4350c1218642f545cb8a32172a6e8c45509e713a46e784f31b17182428d85c30c2e362a6e7c2a508d613a4243848909fe0c1c1bc4dcd8c1a17126e5c2ab054e0092183c3070b89178e2f1861c9b930f7c1f080249b8f0c6c1d583909b8b133427f45a18be21682688c1ab034a34426e1c61b0a2e171430b851b0c1213cc24483789b8313a42804db59b6a185a2f1c6010bc536fe13183fa8b6b17942f885b49b7b07ec1144dbb836e07ec1184db989ce13ca27fc4e909fd36de2e18db58c3218222b5c5f10ad536ce05280a30032016c07c45238bde148a6d8c24b04d936be01981ad02d205fa6d6c31b071533ee058815e81a7034c06884b086970d2c1a784b099f333e467d82791a0136ae14482851a0933e613d828519f10ffe1ee83ff089d36a60238da899e333c413c827719e533c667c827f19e133fe53a827914ed33de6d58cff04ee33da6d5c27d050633c26d4c24f04d533460cd81a919a1369e0d481a5197936960dd84611b470aa4227435586ae0d54258455f8c0e157a6d0c1ad008a05a40c8459d8c0a167217bc2f700cd367e118814b0b131624306854e9b3b146c30484fa9b37139c2c3858f0a36146430485cb1b330dec1be8489084a13ea6cbc239011e05226cac22f092a0dfa6c9c5f50c02162a6c8c6190b0d363e30c85d0860f145c30d43018602017c1834d8d85ce0a8415c43ed87b60fb26c5c4e908d60a9427f848f06f1362609382309b0f10742e84d8587b609741f844f589d2140c2828487084613d26bfc4e9023a35fc28d860909ee121c24585030456360e30d8d818c1a16226bfc4e90b0e185c11584910a0535f60fc82289af70b9c1df4d7989d2170c2e2851b0a2e182430d84f3084613fa6bbc4b508aa13d220ec6190c2d0b76150826305b9106e20d80650839) (ReplayFast.packedGroup 6 0x2bbc1de8af49deb0f6c1f081b102fd3bce092830d06f53bc61ee83df069a09ba777c1d71c5d3bb6161829304bd2a5654a8a3303fe2b222c9c0490b260962775c61b1b0208aa6ebc23b1bae17c2774c9ff025e28b2773ca7b1dcb27fc0958a5c9dab148476a4ee39b5e079a770c0c106052ba65378a6703fe2872525cae915ee0d0c5254edf854a0df22f6c2910bd9148e291836882df05bc0fe4edd9b5e3b6e22f83ec9db3033c07245ed835e17b276bc4df07ca1b7a76ac55902c13a7e1868e9e880b101471f84009da70fc40d883ec9da3186c28b8e269d9f0ce416583369af313341868d789d9b0c3476545f787ae17da383c50d0e0d3b2e6dc8db71b293b2626383671d8f36e471bce3709c13b1600f818c9d870ea428545998b321822700c5211c013b062cd84e09c770aa46e34d85897e36121fac4e11c760fd2740cdc1085a08a22dac2630b69165e2038e248aa7130c27f41478aa6051a0bac25d0675035e0ff817481ab035c06a84b08a6f165c29b418b831611dc0f342d9886e110c16942d185b210f416841e583ca3a0275fc45f07dd3af605880270076031c28e853b1d7704bc06f4eb9819204a406f4ea985223aa22a6c5970a993ade02d808a9d6b11d42854eb380c20dda006c0eb001a06121c6c2a90719129e24c84a7066d3a062308e809d63019402e8308859309f429042bd857a0b242274eaf818e037a756c16b02fd3aae0d6818c9d530ff41364ea7801201fa752c05b06ed124e03880bd013d123624684931d4737046c182289d43151c0764e9f898e0d9c1a24491892208a274ec0ad0156336274dc0b9015e2e5a74cc029005a00ac60241898336062274bc28515e5352e66e8d4b077a3522303c28b0c0d3a5601a802f05a5151629d85449d2711b46e04e91827e2e62747c1a51bb93a3625a84f68a5f14bc29f4e8b88aa13e2744c1f7042939f62618e7c8b9f090c2e74e87884e08ba742c4271b713a0e0dd81ea9d0306ec2274e7f824e08ba73ecdb91b6a140a73dc4db096139e62178378928311544a04e7780e2009273ac4790a1539ce1b384e49ce312f46dc4e6f822a03da736c2351251146e08f851b0a0539ae08f837d054a23d2734c4bd09ed0786047846f03c131a6099813718d1149629286089ccf02e46efcddf02bd379e0fd8de69cc7023c2378e1085bf0a94047846f05bd39860fd822a81fb045c07e4e5786fa0a944b54bed897e0a2c12f47a5866e0cd425f825e872b23643d288d7096a143c46d84c317da395c18a8395114a22bc22a846b1c911e965f688c90f4a395c18a8e608f4b236472b87a51cc62322732c11d0455398e1cb88a50e4e235c6bb86130a3237d417388ae9cc30e2415488af060222941738d72839307242274e5f8a76147272ec45f07e139362128db897db395c5f688d7073a22e41cf88db115e388430d85170792236425a8e4d1cbd2fb62898e5d1cae1e941d488b91192235c1b384b311b212fc5f64e5d91b21e9472b8e5d0a2535fe11e8d7e9cbf389c6dc88a508a638b44684e5d875222bc45c88c911ae12d41b38d9d114a387c5f6c8d108a62fb2371c28703561b8c1784e5b898612d46bc4e5791b2235c25a88c30f4a395c4574e5980ee029272bc2a50e4e047c709837c872b0aa41ca4d799af20de4212842b1c9139566da84fe9ca70d9c1e04e518ba61744727c517083a36e421184fe9c9b12cc23584bf11ae23442618e4b88a6392672284fe9c8f0aa422e825d1c5a0f1c1674e459b6a36e270fc397062a38b470f825d05360ddc08c833a9b3b389c1738d9d0c25390e6dc8ded04552fb66dc86130a322fb2720c313066538fe0d7818c9c7b09542c980489c7716642fd4e398b36101c2704e378a2e17f227dc2a109f538d625b840909c538ce1a285b30b8d387e22e8e1e9c63034c0724e2f8a3e15d40f94e2d862a0e5c12e83329c57150c28a4e29873209741898371097e0cca1c6c3970719389e22a8db89c4b117425f8e1f84ba0fb2709cdb709ed0b7617382dc9bf312d46f2c455054636dc6dc4de19bda08b26ddc0bf014536ce2d385c89b3f0d341bb4d9d8a320efa151c30d05460de21cac395071113ee27381b709f5365615283789b13147c2ba81f497db387c1e0461986ce1382306c1b70461181e125826e810b009c042433d89da0cf2300c4ed1b3d17fe1ed8e128b6b0f5c2da45f9854636522fbc4d11bc917ce2768d8885bb119c16e45f189da2fb22f7c03b1bf117a62748d9c8bbf13ac6f045d9808636ca2ebc2331b75173e27485d687f30f5c1fc422d89da08b21f3c3d507cd037601480dc87eb0f5c1fa4177805605da0bac02b02e9095e016825684ab00b412a4083804e020a03fc02700fd0206013808081df00ec07740ed807603b2078c03b01e103ae01d80ea81c300a407040918072024204ac0390129024e01c8092812f00e404b4187807a061a0c2c03d0309038e01480e284b300b412c4189807a062206fc02901bd099e01f826684d300fc1344265807e0992281c4e90a050fde1eb83f68a4b186429245998c32177a2b3c5ef0acd14be2f7852e8ae717bc2b945958bf216622b2c5f90ac9151e2fc85468a7b17e429e457b8b2a15ea2aac5950aa9154e2ec8552886b17c421a459b8c0217fa2bcc6010af1164e2c9859a8b83164c2f445b18b2617022cfc5930b61)) (q (ReplayFast.packedGroup 6 0x1324246856903f60e2a499c1bb08e6079a1c5c393062a1e6c1d0838a8b7f21dc09287168ad313242b445b99cbe03822b4c4b51fa5123625c848c8ac70e8432c418782560f0a0bbc5690ac6061c71a81768b6f04b46c6448d899208dc0fd848d092e166c2bf85791d46087c7c182030402139410a8213033e031c08082890682059c1b485b90b7e16dc2b48543030e03b42328eea8f371e6c7e188628f831f047e189329fab11b47ec4fd383f608dc7bd8db91fa63f52201c4db08ee100a7ecc46b10313f5e28683949d13087c7444fd59ef63e227e9c609085a36446de4e43823a390a73dc3dd1cf53f4623884db082610027e7c5171af93f367bd8f89085a3f2e2c382289f93110c0f44e9588b23a527e3c47903d514961ea85251af93de60218041029d205e40b84fe8433060407382189cf70c6c73d48f18c12107471088f09d0b3cf40e74e799b02145c742822885fb0c6c08a83a905f937160c08f789b2706dc2f545f38a1a1dca2f4c60f0c1217d42e18e78885f10cc2178d930be508c611a81fb024e08c2183c5e9060e37127e2c1f904093f0e2358eea9f8307e42618ea3847611b40db8ea29dd7047411e8eeb1b810de62fa85c706f117ae23782a10bd50fb622b83ec9f7f116c0e743fb88ca0fea6f0cde109ed3ef60db822e9f7708e40478bba9f7313642584dad875636b2761c31b07520e42274c479022b136476140f9822a03e2246c4e90919205e23688169f6f13c42398da4892f162c7db448d891a125c2fa8def1f6f1874740448d8862123240bc46b102d3dfe7bf85f09f1711cc7c54fb589de11e46d24fb38826121274ac059006a00bc0298f311d2924fe22a893e9f6311d42004faf89b211e41d7850a9f5b13641ae4fab83763a0c0f384931f5305a40e74fa7825232722bdc57b0c293e9622384b09f471174169425787ca095a7d0c12d16a113ee22a846f09f53e7e22681ce8acf06142b385489f3b17942fb4f9b8132030a7ccc4711ed510d61eb846708693e5e18d84b09f2b0dfc219822c9f2704a46504dff88ea135c201423189da171c2e685f51bde10c41184da388b2368a158c4db1bfd093612682b09f23277c4e7840913ad0b3615f82cd089d2d966508ce702562d927c7c07301153dd62988f749f1b101c0b883ee982733746098129193d0bf6221839081f3033c07c42f785fa0bda705c4091c153e2e0dd845b089d0cf609385050a0610b4215848f06793e267228dc09f0f39c46f685f09f0b07e47324f83843e1324271400582120012253c313094d3cd60d18f349c7b09dc71e4591899e1642113c113044d3db61448f6c9ebf130c7af4ebd82063af2737c0cf1cdd1236214848c9c8f0e647234e1f897e387a2ffc4390bfd3dce0838f729ed30a247b44f2582163c92037c0af00dd0c76156831c9f0304447844ebb82123aea06bc1a301ad38d62628e349eef135c7bb407b855601ea790c12b1e4117de23385f69d3b02bc74e4e9b81763a6a716c4bf1c5917be08085ee8baf13b42eb476d815a07cc3b6856c9e2b02f478a4eb589ae3ad26d8c28b1b61164611b85911b7916e608685b89eff37bc30a84f69efb04941be4f7b8846109c7514f79843e084a7bbc3af1d693dd614280bb0a293dce1a180cb01dd089e26f82269ee305346dd4f6f8076041c2904f6d8356044c2904f6b88b612127b4c11309be0dba796c1351e593d9e2b9855a9ecb02fc0504f5781823d5a755c1691d553d8e05f830297db116422744a7894e0cdc19a8bed06c13d86146826c9d4b017c75245dd8c2217741f4431d863a0e3a7afc4b51c9101ee04381bf00f53abe0808eae86db37742de836c9ebb115c1f741c380d6070a6c2c45d1b09070e05480808127070c227400f801e05da037c06f01253d6e095802701723ae60818eb89eb300fc7004f57858a022a7aac3bd0a453d4e26f836a9e3f030478f4f51817e027a7a7c03f1e453d362498e829e970a441374f499db605fa7a3c2c506053d1603680809e870c541c74f418b0a152a79fc55702c53cf603880bd01153cee06780fa8cb30c541c546578cb2195c03342c9807e0b2279cc16b03f93ae601d81331bbd38f601f82471c79037e0848eb880e701cc03a844e800b00a40b185570ab214ec290800501bd024e16d80929e4700a47914f25819207fc06e43fd833a3c92127c29107fa093a79bc51f1e6b16141124e8f8056041c01d82891d1d16e606f85b906d13cce00e80a09dab02dc76a4f3186120c0c22c82d69e5f00b41408ddc9e5b01bc0484f2b8686293252cca5b077a2962794c0ab14253c9e08080c701d53c961058224810701b40414f1d9e3a2b8413f8af29e47377429f80de9e4302c403fc06d00fd3c7e163808a9e3b0a1c1418ad68abf059c2af476b8ed61dc278dc2c706013c6657983bd15f13c5e256849d06713c5603880a09e273c4c55c819b15493c4e0d4819f152d3bc61478ef095ef29fc578caf1077a2bda788ca2b077a28a2787c12914c13c36539812914ad3c2e53b812914b13c260818109148a3b645154ef99df21dfa783c5bd06dd3b6608a8ed88edb14c4048476b87b60f743b684090ed53c1656284df15e93c0e4dc840913653c0608180ec948700fc01d8a429dff02dc6c44efd811600640724efb894a12b41ee83df04da0d8277cc3db07ba1dec20487749def) (ReplayFast.packedGroup 6 0x11de1dd82e7060235ba08ac9df0efe269c4b58601106a11e408a898d12d611dc3bf89a7120e1f9c1d68eb513aa232c306460191ae08cc23b877f134e0bf430083ad122518064c688d703a23ad44ea82630306355c6938273004606522d4c1fb0c0111de2d48477106a1dfc4d3822d07760ea41d687e712d608e40478b8d1b76028c6518ea518fe0ef465245a98efe269c11683bb12d6250c15485a892871dfc4d385e7862a0e4223bc4770efe269c11683bb12d629847da85a992920c041738cb288ef1dfc4d3896b075a1f9c1d4898d037608b41dd860b1f8e060404685a913aa11dc46b8949060208d41738ca28b531dfc4d3822d08ce13442f385a91c22378c4a448cb845a1dfc4d386110b4e0b744654913920e1f9a3bfc9df0efe172c309860c8eff24943bf818712d508b6152877f1286277c48989a7124a0494116823711ad26767438e70845b24944ce85cd0b9637bc309822d0456109c73f499d9226395c4d349138726244a4a1c50f13c1244e4ef850f13c219641d087e7124a35fc3bf4907823a1dfa465c38d1291183630684f6911b08d46f3487f826a2efa306c4bd11190a9615289c68b930a3413744d189a21832152c5c9054920a62788fa507211dc61ea84531ba635f22c6c60909f1132e1ee83db083d0a963b889130b1a11544a18453136a21fc1ed89c11b2e172c26588291f6e267409282a48997244c0fc858d08a626d422a89431382272475184cb1c1226ea2c6c9c91226241c4e489130b1a10b44658dbd1bde185427c458d939213e4304841d0b1a37026cbcd97138139fe2458db89b2f14344e486210b1e244c465896383f6133c11b8e808c1706ec305460d88ce36fa305c47903cd0a96152837c8b9314344e042a5854a258a2c6c4cf119515ae2788f968a9b36e46f6822e84130d14305826704121534075454f8a1a26a216fc50d12d9078e0938e7f092a0dea0f0c30d024e0dfa0acc239024e0a942a781590b1a1724306415982b2023c2378239036e15ac2d381e103c60b7c0cd82e91dfd153e09382a51b2e153c6e68d810c1b0dfc24a860c9cc3131c131846707e918662638618880b11c42024e53852209b26c9c4ed1b250f9e2298e6107cd37d628688e69203101c1308d8c91f3055c72948bd9202059c45e48ab82ce22aa1fac40907e922ce47c81671165368e493892382ce2362453c167114d16be08880b90b5d248612282410de51cae0b3872a901f059c3d44803900608dc40745038e12140439444918a0a140c2168490921f0eb473a4907846e232a300c0e90c0123ce2298eca91cb3e742e44847899e3f4a406c4731b451ec623984848e77090c44e455f8abe23944068de3120d157e4798edb121e0b9c490873b0abe1ec46fa88470ba5247e71781a70352138a406c55f0f621cec08f891f0b96184c4068920923f0df415288f2923b14341db42f7897e09741688ed305ed23f61d6838c8abf24842af86091019157e48e8923083a157c47e8e2111e5157e490891f123a248c2af84c309fe211c30d491d8a1a247272ace551aed0fbe25f83ee9db7144448e48478a2e203673488468abf24742af880d08da1434491455f9f5e248c23588f2833306642af400d8a8e15940064e959f1a0cea2dcc10d019216e2723c2a91c8d3a1600c8e7b80b60392739c3671b3939961868d949cc3176c6be45638726158a72fc47303763a140f44e1f8926073a19ec23d0679095e14182569b4713c46d142278356089a1c5c38b1c3d123622b848c871712fc1c54e4785f63a52705c4f11cf50fee26583fa9c13104c7124df182123c8a6e2c40913a1161e2c387169b4b0a641814d8d89ae3ec22ebc2351b1916260ab811d0bae16246cb4d8d84661e4a218c5c70b9a17d46f78431045d360e286886692d305b40ca495b8a1a1c4a40cc50d111d20561d689a88ff314344c747c988e212123e0cdcd0bbd1e6e28687808ec3016c181474b9bda16fa38bc1fb046a3992385c1670f05171611987fa8b3335f42cc8e0a8b7f07ec70445b7837a0632125c24b04bd164625f8eda8ad30234708447789e20f7423b8da4892f0eec289448d88e23eca201c12504550e2e723838c867712e47c14219823a1f5210ac2530675061e1528f7c82ef0b9c0c34167846e07ec264838b092e166c2bf85790ad23a8c10c85bf1be2087c25c8f830406186c1008215042613940cf8d8106ce059c2a0854b1d5e3e142f7416782ce05da10cc23703f613241c584970b3615fc2bc85691d460864246821f09723e0c10182150426139420381810b220d9c40c87570f92256c775840308ca25a22c8c1fb046e3dec2358dc10c3e186c2d085a71b0239846f185910dfa1d2c09f8e108b2316dc3e0448d8f361c5a10cc23703f6132424b857f0ad208642358fd512da218c6e28932843308dc0fd84c90716125c2cd857f0af215a47bd8ea30b2237040da861f0c3618842d08d810a3239846f1848d04321714431870b12b508661d58dc70886079c10c81528b8b13242e287170ec21c2e10f84b91ce5171626485c5043e12e410184e5025a0d9c6c689388b8b216443582e706ce0efa246c70b10321fe440a821f097216dc1014187830e36321c5c48d0ad20e2c440433d8b8a360c19e438b899215a4246838b0b7f08dc431846b1b82186c6c085bf1cc10e2e2b4848d0e2e))) (q (q (ReplayFast.packedGroup 6 0xea41ee807f144a0eb407c8a41159629cc09d85390a1a1f8a29cc3dd15be102c1d483ad07be09cc56a8acb00fe289407c8a4114e604ec29c83db0c521f3c20485d715c118a61ee83df04e62b5429c807f144a03e452083db0686098c56c87c302320ddc204829b15c114e63f287d304c61f1a205c629022a102c1ed83dd0a72175e286841a8a732b8429c85d68c53143420545c987b60f74781440b8a262b6c56f807f144a0c941cd8ad908162b5c2e4862915791a660678dc88c5301fc5128adb064a2b6456f839b08162b5c14282b302262aac05d82f50b5a16ec1b4833f0761175e56c84df157917261de8a72881700c41ee83df05f20b1c1d8826d08163bec2d2c043106914e603f8a2509a70c9456d440b894a12b41db83b1056b05341b0426f87b60f7426f8ae103b3120c20d41d38a1a045206ec3dd07be172203fc0dd1e1a01fa077c3c515bd03763068abc80ff01fc56b8abd0216102c52080c703a627dc0ec80dd0b4a03ba0eccabd03fe071c54441d388162904063803b00fe2b5c55e810b0052279c22083db087202d407780dd03fe2a246d78ef515562a7478e8485041e02144688e2f11b20ad40ec81d30ee103be063803b15ae2af4085802907ba0f7c29c853f0a86377413a8f1d04f22b54137833f01de083c4ed8a9c881701fc56b85a508162af4085802907b62aac2698a8914ae36bc77a8a9d15c2071c23489f70a56175a269c4d30a7e2af47928a5689a701fc56b85a509a515ce242811489a700a403f8ad708162af40858ddd007a2a7455e83db1b5e2a240ff8628881709d4142827908162b620afc11706a20dda03fca5701922af4306810b00fe037429f853b0ae6155c5398aab016e057c099813515be29045078f7103a207ca03fca57157a1834085802907b60f741f083df03fe2a240bf8ef5038e2aac0328ae113ee02cc03f84d30a5918360d38aaa89a70b2426945e183520b222ebc0b300fd169605d8aaa89a709b456a4469807a067c28e440b86a62b52201c0ab016e28321fcc40902290fde4e08403026604d4502421b8252377a0c1c21b03060f741f083f7032a102c4098a23153208341fc8a388817060c10d83f7046611a42e2883d07b6102c6be860f0b360cec41d446987ee293a205c91b046620c21fbc4690436110422483db08720f741f083df0b4a102c74181e7039e026c0c0819113b600bc79e802500ca09b42eb85e107ee27344e989670ef2134c2338e690c2218242f285c31b7e061c4c38e3b13491786234821b03060f7444588650bc22b24575820d04c6293407a886c8bc30f6c1ee860c87ef11040c1844903ce276c2d2821b07ee27640c1821b07ee110421c8485058a0b1c3f345d78306169410d83db07ba21342af891b146a0fda234c183043617843dc85d70b4a1104224843908d117860c1821b0882112421c8235047e204c2d284699e9a073a205c4410892385a1fcca970436060c119823f03b61ee4505814d15450fde5648a95041a286a10dc21b07ba235434a869907b6234c1f088df0976237420484c515922ae41fb8181032a07446be8a810c22183c08780b70bca166c48f83f904f613821fbc21b1572060c220844903ce2a940ea88068437086c46f421d87b60f74288841a84370f6c46984bb0882060c22489db03ce201c1ee88d508d2101c6be86110c1e17942cd821b0a22120c46788dd098a13841fb81d515620ef4535421b87ba0f6c20d418387b6060c46988df09760f7446a88dd0812131410d841b0a22120c4678d7d14e22b3c30783bd1d81086e1ee818311aa0f6c469840915a506e65418a968307086c0dc81830b4a2aec554821d150e34440158a71021e02dc1ed83dd1116221c343840a8b4b110422483dd1b42079a201ca37027e282210dc1b904360872170c45313a10876220844903ce276c569421b8372060c220844907ba0f841ef8abb03ce2aa4538821b043a06446d080b700ca01844b58a8703da3b64072802b0ae2295451f80c50a8e0b2409980ed159a0cfc13741b983061fec0fb870d102620f41ed883108a612ec1ee883309a6111c1ef8fcb1b7239e42168433037218242d285e11b223e142018793104a371c40d8273103e098c6df8abf155a0b840ce876c9507083c51d49db87ba0f840d781908817102c717418387ba0f840e881950306276c1ee855e8307060c54d49db87ba0f840e88195153606dc0fd81d107b60f740c189db139a277425b84531f95293e1ed83dd106620c4204883a946b10244964a238abe060c40949db93b623740c1883a94373b6452649d987b60f7408a8dc513b1281e5038289050e2bb2503ce9715f1278613e827b15f1277e1ed83df1dd9177622984bb0bba35f24eac3dd07be09b22e2c5c5109926ee4dd89c9825e04ac50d49c79d9e097a4e0ca35140e04e452749bb991a28724dac29b0995269e02f805d099526360d181a7150525ae5438abb03fe288a4a4c1a7016e07d24a1c2c504bd0d4e1ee83df06a609ba492c39904bd244e05e8066920f07e410048d7835e3752465c3dd07be394a41ac0cf1c351f9e54883e515b51dfe14a83368cb3002475d460d912a221c204888a87f737ac2f183fa8c030c3472d457b80a201341bb455388d6154a102ce690af608121b1c043008e0d8a23cc3930cb108b61c688e6822b249408a84970459) (ReplayFast.packedGroup 6 0x27ec2068a12819301b403f832d13be01ac0648aed145602e40ec851d14b214ec06f40c980da01fc19689df00d6137c16a83bd1e2227ec1658f3d1e1629642a080c91e450b56036807f065a277c03581d9054a02e42a083991e7a27ea04dc44107b610e41ee80291456137c242809a859301fc03680cf012a0f6c1ee803904de137c15286df0dce14441fc426f93fa103450a41d980d61474024853b0b623da451580df14b5033e067815f835206ac55340cf832e0f741f08ac9033a06445524095812a01ac058807f00da277c50380cf02be0cb40028a3282bf01ac0958a64819f01ac0af80cf0256294a067c07f00da277c0af809500d602c40138f81140e033c7ac8abe82bf02540358f8100fe01b44ef8a0703b2057c1968a2a82bf01ac058802700fe0f6c1ef84df054a057c1968df7007e289a0ecc09500d602c40138f8100fe01b44ef8a07025e033c0ec84df0c7638020ecc1d915c9033e1ed83df0516097c1cc876a812b01ac7c0807f00da277c50383dd15e23c640678f11012a2b0c0d581d915ca181c1ac8ebd148907660d5806b025e02c4013803f05921474296853b1d4e3aea04ac06b00fe01b44ef8f19019e3c447c08a07077a2b040d5806b025e01fc03689df01620f7452c809501923d3a067c07f065a01b6035826f1dca01b204dc6e507f21b6a036c2d500da02161ed83dd03b101b6035806d02220f6c1ef807f05aa0a4c12f82b304de0f741f085dd08d206440cb89ff01363bec30385c91486021204dc06b04de0b541ed83df00fe0a4c12f806d093a11a44ff83dd1b4215cc1f08191032e01840ca85dd02220acc2568337006a033c29180f700d2026c04086cf0b7911a613789ff1e2601ac13785dd00da04441ed83df00fe0b54149825f056612b424e833707ba11a477d86070b921694042446980d602c4013811100fe00d42918069010214ac57e8aa1051211a22dec5bd1c051b3e1ee803f007236c450845d78352069c56445bd80fe0f746d885c880db0b5403f8293095a127419b83db07be097c159826f13fa01ac058806d0a56155c52d85bd1f0233ec03545bd826204cc7378a4480db02040368a5a86df175c03f42d595ea01ac577807f07b60f7c21c826f088e0b5412f82751dee04441b783690b76156477280b902c50dbe0358aef00fe0f6c1ef843904de111c16a825f05160a5c13a806500c61db457e836f03562b121b7c33f0b7a0f6c1f0836f02fe15ca2decf3b14850dbe08880b91dee37742de8f0506dd09be035807f0c1a09bc34cc0b915dd09be256849d04de0cda29cc06b14ba04a4516452380861a62137ced900d63e0403f860d0a46281c77b81c715fa3c1457a8a9104de291a291c07f07ba36c45738af504f600fc035811100fe0a5c29c860d1dee3bd4548802b0996065c6ee85230ab60cfc3bb8161026203e2316c13500dd18ae7b381ec8bbb02dc05889f28b932784572828915d50d0e1a185228b4b00fc01e8a9e8ae700ac01389f08a8302e4794452995f23cac57541998e42059c399406b80fe177403f806b14121b3c2948297099629bc53581a714ee02ec50e810b00520f7c1ed829704be010401a844708720f840d781b114d2299c574803d033229e419082d500e2009406280e10a7e15046ee8f3519fe083c1a98a36833300f453580bb143a00a414281988a7b112421c81ce8a5329ec5408a6f0bba0c8453c84df088210e42b9440d85963cf21e3c5c90549057e145892480d701fc36a815f00d507a638a870f02ce1c420e1c62d0c7a059c315415f87ba36c401a84a5095a0f6c1ef8a7505b629dc53f829313be183412f89ef0566009c05481c30a5a14f42dd815f064e29e413d81e9146e0d841a18f6f020e1d6c0cb836b081a132c54041e9811a16920afc4ad093a287419b8eaf078e057c51b406b8daa01ac03f83dd1b620f6c03f8529052e0f7420f808d088211240d78aad153e07a40eb87048a53175c57583db07ba0f9e3a8874f08121d5204acdb115c501ae36a807f07ce0f6c1ef8a770526183412f89ef0566009c03580a9010214b42948531012a07443ab88d714d2075c535475780722a0413e875714f20c9c50e8a6f021606ac290475780723db453743e78daa0b8c1ed874f0efa101c1f387568efb110421c84850ea51dde57a8343148d1db625683db07be12743bf825e8dab01fc36a8a7b0c1a29dc057803906420cb453c8539143a36ac0868a810052071c5358da71b111b564f789bb0d9f0cb453d460d87b60f7c149894287cf12ec1f345dd93be29ea2ebc28b13a914e625683db07be127414b89c681df0f141cd407f95b603bc03f440b894a12b4021804706c10a460208e7684df3a3c783407f80fe2894539826f054a0a4413782a514e614e40c1840b02ae2af43068adb14ae04ac4fb8aab058e3c7c79e8acb00d2283c269c1db0ed9102e1ee877d1bd6186c28b83db0eee35f43c242918bae2b5a137c07f144a29cc1488ad5007e134c098840b0f862b6413d8abd04de04441ed8aab034e3b5401586d50bba1b3a137c3bd15ae09bc55e47c3888e12b4192838e89a7134c148ca7315be110421c89d51de20a441468ad915c22b5c1de84850b9118a608c829906ed134e29c8adf00fe28941dc84d31cde2902269c07f144a129425680e709a60d822ebc3bd09a62b6229ccadf0816)) (q (ReplayFast.packedGroup 6 0x164124850d0dc10e2616880cd07121434337438987120b4428686ef0d4e114c34b8f8687130b442868684868f04bc0948b3282c7058c5e142fb83f23a8a168c2d10dda0b4435284c305f60b4475181f90d010bee066866d05a30bec08a84b505a2389c304841d0aa61ae217dc389068e11b417d82d108aa3e2426184cf0d210e2625d84bd08190d1e17d82d1019a196c25e845b08aa00bc019865f039e07e40da8fca85f7116c1688455019a00bc01982fb047608f432d864703f239c430886090c26073c2d085c31b2214640da844d0c4e17e41178665068e199c0bb866285f7033432f82410d150b46066845105a2198433982fb04761a6a17dc2490d5a114c06686611f0e1a6a168c2d104920e2422983f1081e08ec17d440f819a103a1c4c0cd0cd208ec35042d185a2108c229840d019a092433485050c3636041c486a085a30b4433b84f30cf60fc61cb8e4685a312f41688e4507e10b4626182d088a300cc357867f1b0a1b64229846908a2130c08a4469819a19ac120868e88a312f4066866b08da3e22207c66309e6199217dc69d09e61a7a168c6b105a20e6417d440d849219f21f8c0cd1d2637042358662871308ec2f8430b9b22107411e8490819b381c1f880cd005e00cc0dd81cf087a0c2a1a3c31507260e841c4430b8d960c541c9838e819b0c2c06683470dd10c2e1f88031005e00d41858e070d5d100e10f81f704010fd62a98db51aed0fc606684fd1c0e144a1c8cd7b1b0e154a1a3cdd11c0e1ae2168c6ed0066361436e845300a600bc01a80590d7613cc366839705523cc4168430b87320cd41e882d0819b033470386ea849300cc01a84bf0413115c1f840cd8a1e01540188033006a01641c8840d068e0c4c1bb8335019a1b1435d86cd1cca172c3098d7d0dba36141cd40cd872212d41a38313081a0fd401982090d6e1acc35a8df90d5236140664209872212d41a38313081a00cc10486bd0d9209246fc8d850d5508261c8840d04120d1c1858035096a0fd401980cd07e2114422b8ecb0d950d1e10483f500aa00c401a805906720ddc7d78468841310341c883f5096612fc2348faf0492033436286bb0dba082436642498d7a1b2435b86d104130c3447940cd88d23ebc0668e070db1033627383d51afa183c30486130b66166c2e1851908061acc35a8367098e0c3430c8e9f0bbe0d1c1e084e50bea103c204824902060334104440388a6143420186ca88d31434327440d87ea11a42068e070c9d11a602a805909d20dda206c031006a0c5448784990671100e76686c287f32fe45a7812d19090fd60988053002606ec04f8fc68723143437441e39bb610cc0f1436f827e312a1a9cc7f1d22310a19bcbfb1f42321a16ac10f18290b2625a8ec8852f12dc1fa4295808a010412bc44d1f91003e1f2800f04ad0a461c8839a851718ac0b0424b8516092a146c18d1d5605b40e7426f817e0a34799826c84cb0c7c19484b083b30cec38d41639aca0b6c6b040c7818e01ac0b180e1141202b4535416381c601ac06380191e3e29ea071c06b14ee02ec53540e1805e0f841ef829081bf00141298f168193129425680c906c1031e06380b300d629aa064c28d1df5031e03589ee812b0f741ef8f6080ff091c132406d8ace03aa035c0b70172100c2ee8ab100e23c7c559400580fe01ac00281d90bb9001603f806d064201ac193876d0566032414b807f00da0324035860d000a025406f853f01c614cc190829506a62b9c01f811700860424014803515de09e43168ddd142e065c489400580fe183403580c9021200a40368321000a14fc5778ab3148e00ec57d8ef115ce09e40b18ddc800b001403580c9021200a403f806d06420f6c5778ab3148e00ec0638eaf15f603840ab8ef115ce09e40b18ddd0a923c9c56281ff041e2a446d78aa082c70f6c1f08197034205fc54840e3819201ac29d80df012b01fc036832114b9001603580c9021200a403f806d06420c9c3b682b3000a18342ee8ee901c60dbc0b185570ab202544f985e113f1058e035807f00da0c9c19080050c1a3ba42ee80c90212058a071c06b00fe01b41938321000a183477485dd019204241378f3f00d601fc036832706423ba42ee80c902121db4159853b012a038c4fa81ff1dea27c2137c06b00fe01b41938321000a183477485dd019204243b682b314063cfc04ac52b0a761964040400585aa0cdc04a815f00090256143826e800b025416480c9000a01aa19bc07f00da0c8457e42d5859201ac0648109005201fc0368321052a0f6c1ee841f032e06bc6d885a505aa148419b827915dd0cde03f806d06422b9a16ac2c900fe01b419083270eda0acc2d6826f05ea09e457342c980d602e405b8ab0852f27fc0588a5d01be14bc04d426f80fe01b41908aee83b3183403683210d3201aa064c07f00da0c9c1908a2c812b01fc0368321064e14e2036c07f00da025414b83db07be097c16584490872132c0d881ce813704ac7a2409580fe01b44ef8a0700d60f6c1ef8f81019e025404d8af3140602e419682cb1466097c014828b15d600fc28e853b01be299204dc07f00da033c04a806b1f02277c50383db07be0cb404d8ac113ea288405c82cb0052097c1458abf007e147429d80df14a5026e03f806d13be0cb404d80cf012a01ac7c08a07019200e4164826f077a) (q (ReplayFast.packedGroup 6 0x1ada342c03f0d091aee13c827f18dd04060808bd1020a2fc235cc6b9026e04cc62d46b9992e04ec61746a98d5a1aa205ac0b701691ade05a80bb01662d3235ac28f1b3d085624e82148b3316646a68c67041e348a2ccc59918c6082c6294599841a084468e4145854a1e3c3ee87a30b321f6205cc0b902891ace0d3819b19911a8e06c853a8cff02f4038867e8d4300b40158c4c8b2316446d7469b80761a82337c03b0d450d4e05b869a828b0d4c3378b87028a30b2348c6910d351ac6099813b19511a7e084869e8d5f06840d38cbe8d2302ec34846ad835206840d386a51a251aae3558d4504ee351a355c28304fa34fa354c6a50b251a9e1f084b08d4b3b7433b4593834606ac68743e580560f9414185928d4700fc01e8c508d4300f401c8b7a8d3300ec34c413f827e325c0a28c2e827f050c09f8c5a8d3300e45bc42d5821a0b5209ccc3702763292080c10b0212040462040b98cde04e409e813b16ed02d605a80b101722d7205acb45016a3362054c699172e02a45a2469f821e040c5e9469d808202f4033469b9d3a3a6c5d84699816202ac584469785360dda313c1050c4d1a460568b9c8d1f04ec6ef468b96563c8461a468580722e02340c0ad01662c1233fce7501410d0e01d83428cfb07540ed8b6c8a8b17bc2a28eae8a6f045c1bb43b589de13c41da407f8872111c169406f85b601bc29b807e8cf700f401c8b948cef19dc33d81a90336348233dc6771a2a067c69a4677833a06ac0d38d18805f0404106802f1e820892339c4db06c104e66188c7f02722e32337c66f028604dc0a08b788cdf0d4c09a813316fd00260eb800886df19b41b78133170919b6644836f17450c1660f8c1d060a3032335c1670229096e12d80248cd3154c398466781e6046a2dac4670b69199611a872c8cc7143437c46618cc208e411a87008cc31bc411986f28cbf0c347198e6488bf06ec1ed845f089d196e6c8841d12c5196627b84b505490436086811102262fc2327c0c105263d1a323c395043e04521b7c13506dd18ee5ef8c7f025e2cda316cced183204a465345f7803617da315c2330e59039e0738e0d026604e45c846278216043c5e8460d824a1eca303c01f01c917fe1d8815283ef07e40fb45f9825a04ac5f945f7803207f20fbc1f7113517ae02281af00cd090612087028bd31da439a82370e45178e456823712c917864638237137d09162f087f3048a1e522f0c24104861e2a2e2c02d0056009c5ab45b78b6e245c4678233105916de2db88090482226a2dbc23b046e1ffa29ac125060d0f2e1e58da48a0b338466081ff17e50c1613b8304891f30ec09c8b92890f0ab41578024885712c41998253000910a610f84c909c90de62e2823704821fd2151c1bb0b6d024601d8f7304f638aa036c0b909ca138415186e2801b10ac21483788017121c24785048013066c006853501220024005806c8bbb04ec078c20d01e10d361a683b08457125411545db824a37822e4c31704a116f6013802b005a00a46038b1305963012102c4bd0409168e25e85a28b5f17dc2f18e208b53144408a45a3805600a47e243e988a635f42ed83e88ae712f40fc82048acf35dc2d18e6287d300ac01684bb07d111a60ed846885ef064c0ca8065004609b2009c01305ed155e00985fe8a83004c70e453f8026372a18bc013062d14ee0098dc8804b004c01240678026019a1a1c107068514e60cd81a71a3914ce0cd81a7174d14be0cd81a71a35149640182410476227210ac4ad042a0012291c4ef1f711416709837a81d7041407544fd846a16a223bc2b308ed13ae14285ae801f0694007447989ce1dc21cec39d08f113a625b8e608967116c72f44518976114224fc4bd120d01fe13b807e88d302ac796445189ce1492207c4eb0bd10e9e25e8f7e874700b471e439f83763f1a04bc2b7012d08a628b8d8103f239c421382288633004c12e8319062e372c04382d686ff04d45c1430583363bba168c499093e0d82151c111021e139214fc2a31b660b7207ec35101f9086e01480b7026e086a124cde30761077670c80a3013e0c24181807708e62fb20b1c13301d9033608581ff044902be7ab8f1f0669026e1318e9e812f02c404d40598052009c588405783b6075c6924055976a2eac0ea8bbc80a711840df8087039d00d608380ec8067163c6f785cb0c2a0dfc21284f8806302bc16d8096805f083479340178b7e37b46bb4015896a0452009c01305a201540668053006601642878309002a19ac357846f002e361436c4017806a00bc00980550d5e1ba427380cd0cd6118435182d3036e0a7c3b8401580aa1ae2009c0550d72033402a866b05a2092402a86e9097a00c417386d308a2005400983a3073e1b0c6f286ca8027014c02c805505660c141688013019a02840178017006a3ad41368163056e2c3200ac2d100aa033400a801700ae016404782db03be193c1d38eb5031e09b4694403180aa0924029805905660c1400980cd014200c420781dd16e607fc5dc41dd80aa1ba422a8249097a139c029805905660c1422881db03ba2abc2f586091b71114602a86e908aa09247c386a2881f01543748455049212f4029805905660c140198a8d1c4e18246c986a285a3015416886ea881b113416943f184663e1a1c4c1ff1979092633f805587120b4402a805300ae) (ReplayFast.packedGroup 6 0x77a2fcc63b0bf22d240948b1a885712b4252842a8cfb2fc45a3812d18f9164e4058d7d1ce221e222fc67d025e1c3a03ac38d011601d42f3442b895e20a2056c697105d00260568008834b164c0d28d13034234d2154c4f1087a110c1548f8e82671fcc0998cee834b06a40d2407f800a094c03f41ff99ce2fec0ff8cc48283127425784ad085504e609c8c8519d60504623441988be06ec77144178832105c0334135826a33ac09a8c8502862e7a417c43d0886121209ec13d0286321a3f9c1330fe5209613d82891ab120860ea819b1c5d1ac614182771ad91116222813710fd1116654813d172504ce09986b1187510fe21f84450909206e01f8039173504ce09b813318d9204e10680ea827331a409c41359026329409a8bba902704dc09e8b8e901f1d6c152480b88a624fa404c8e3128a059c45147378e6e0a92401c05d02fd12ae16d84aa9003041c0898c40815702ac66d8b9f19ca311c0048ccc8fff043c0818c648ebf1d7c5e747f399120504625475f979a0ef45d0430980c60c22330c243047a1c6a11fc661047d06660cc875e847f1c0c490823e8fdb1fb43f9430980b60c223fac2a906011fce1ca8e6d0fd51fb61ca823704861eca107cb63165a083c5ad40ab8fda02dc0558bb28fdb336c0568b9e848b09141bc8842847f1bfc11f872c8f0b23ac453894e8e571d0439587848fcf12d473e47e5906220044058167105d1e8e3d187ec8fc727944cb89d313ba25d41b384e88fb3166c3e9c42911bd1f3e26684cf116d1f0e3e18d0885f30bfc17c80668ec3018c3b047c39ae60ef46ba47b79b9e35e23adc75b12291df623e877c8f47203c3db46e9889210e41ee83e1032a368470f86e88f2320f46fe892e84b7014c12d43a7874e0452061c2ff01851c2e0ee83250d010e9e39e870b0e4d08ce1ca87910f661e5c3f48233074d1e2e043825a8de336bc7e88da08dc3252405b86f087cb2b1c5498add0dc229f45248aff020a05741f2472b8e561e223adc75b1395101626d84048eff27144888167119107760ee8bfd16a604b4644477382ce1e8a39bc7730e4b1c940b3873683af075c387c70f03aa076c583470f8e1e2c2a0ebc67d025a075c0ea81db1711075e5c681d7191d19f633e8c0b03ae2dba0eec1dd17ce04ac59241dd825e04a459f40bf817e0772382c705050609dc5e5477d8902113a125c24b091a36c2348c1fd1e721a422e4c6cb039e06fc2e4417984fa0a0c6af407b80f605e236ac29b0532121209dc6d50efa04ec0998ca68efb30e409b8c6a8eef09e413f8d5e81671ddc66e80b316a11dde05b80b116c11dc614c8f628edb0014141827715d51dae11c83a68eb7059c4664757888e371a3aac909104216fc461409988e6026474147519b9e362c27b44eb89d620aa391c00504a63c745408af3140629947ad8a4c88970aac050413f827e1c8a21dc43b08960b4a0a8cf3d02a20e6a3a7c7590eaa1cc40b3871e8e6b2de40eb8c3c82a30eac0a847339c56123a336c5ef01da032c5ed448f8bde03b40658bd684d31674134436f86de123c33645dd9a0a04a465a41a5834a06ac33b8daf1a19058e065816289d7272c48a88811bae26f20b7c0d302dd0a5e262829689570ef427544a1894212aa16ac10905a9068e08185dc82c7040c0b140cd83460332374c4410dd11b2614386c88b27069c2c945b9805216e2391cbaf16fa05045c546ed945e1bb453e4721807e00e45e446e1807e1b82388c14f06a20552354cf9b0bd6079a352c6a50d511c3e0eb8b588e0b2f1413e8bc08d5f129425186e4895712ac25786d082eb12fc0ba46458d5e32f40d18cd28a4b1494322892d04662372322c5251075070e0e186448df33b640a946f19ece0582376c12914bd1b8e65c8c2902523422340cb69197204ac6844487890e3d0a132cab5156609920bcc25b02f21b8a054c68101511b7e36f812b02522c62369c6d317c21bb464146d38da61bb40958b1e8da71b4c5fb4437888a10dc79c81ce8ddf0aa41d946e588c207142274347868e31e2340c0b70d011b8e2308691837a073a1a9c3530d210dfe0ff802e866f352419b80ad17990cde3778d4883bf0ca436840e78dc60cda02bc6e501ce0dfc706405580ae01540ef8d3c8ddf31d46a88d2b179a00260828008881b10fc20646e1807631ca36dc6db0dde2fa21a3c6e1068e04ac58b46ef825e2d02376c129025e2ce2375c439088e0b3a16bc439088e0b5a12dc53f04b61722374c44903d5077e0ef8d168d4712bc25686a28013083c004468580761a12373c6770cde1482372c0e718711aa635486ad1a1a069469a46e39c1e2f940958b228dc30d1c5ed46df966a04bc5ee46dd80ca3aca36dc12902562c9a36cc9bb13de27244f4812913d91b566248ced0282321a02bc05700a907b6290857103da07540ed8b948d9f340c3678cb08d3f342c65d81291855040634f8100851f2ffc5aa812d191509c61478270839307040e446d3825a2d32368c1191c611b3e0948c248d9b06ec72c43ff89de37fc6c68da907fd0f5e1ea83d71399072e25f8ebe8127072c04946cb887a3e7a182c30516e517262e480248d930a0c13e8d5a87132fbc1c48cd28d8b34ec66c813719351b0e01f803d00722ea2349c6930d12168c33846bd8536370a35bc029005a009c58e46a79e923ab435340b5816a))))) (q (q (q (ReplayFast.packedGroup 6 0x4860fc8e690c12364430884e708de06dc7de8479086a04b44c3898b040a104c0b883ee802311ac1bd400b845a004400582951c42187430d859b1b9a3994091812109720d9c30c8407028211641168e210c36373473286210a3213341df82e30f62378c1f641419c42187430d8dcd1cca048425c859b06ce10a446c41239c42187c2d3812306ce0e443c2412388d61334179894f1c22023471181148243378c4d6401180160fc44f284c712ea24bc0a089b1045a0d9c00884070242254c22c812302ba180c28c83bf05c61f220aec22d06ce12e43e9412387161f8a090c36709720b9c1df87d90ba90046263814113620d9c25c86190c0614641df82e71bc6254a005c22d09ce12f400584cd1ca239a430786090af2166c20e8d911c4237ac27f842d036a0d9c30c84e508520f041df822104460574143889903f2168c11781170242048c09482050d1a012428e85c1002205cc20841b591ee211c4584177822a0d9c21488ae801708b41e584bd1cd2183c304859b0b8639940bb840f001505de1168e690c1e166c1f883cb097a0fec73486130a3218246c886110b4e16840c1892d03f205dc7de822f107606d4216880d1be615a44a841779bc6254422a8176881f0d9c21488c487f70d9c2148d9d1bc622a21f8c49704590f2e25e8e690c1e166c4b98367085222d21d0c40707950df625c8428824b0df4484400b925a07e44d789e507420c3409284f70016103a179c2f312550fb641182fb12150f660948b7486f70dec27f43d799ba327c0958b6087ab339c7c98c1686f713341bd43cb9c4a3e421d0c895097a27921bec16711850dee26184cf11750dde2638140868337ec3c8431f91562562116c00d0a2208b2183c3070aa508b6006850f04590c662e586131d190c3e4918114860f186c28b8e8c859f0e344a3422d845a264447f866b117108b6116800c852b22cc4b8422d859e08b44f1866b124d08b6167822d12520b3c11684d5022a25bc448856313560506186812502823992116c307052a0c3c710861b0a2e04544848d77074208b2187c8f5060f13540fd865b046e3dec2c642f391260bec41c42cf859e2362172c46106310b3e46d84cd022a12d46bc88af08d6392422a88c307420e344524295861a35e472d84bd1095005e25e8e4a801b003428680170edd092671189331f163cf46d086ca802f00342868016845704941158f94840304940d4842506f906a66dc86090b8604941be837b086612542a6411787b20c3c2fa4017802e045c152409388c2024c1694017801a0a941d6838d1d6a005c4bf89c310fa26e44b089411ce218442f281a909a1005e1d6838d0402211444088530fee005c41f4201875a0e344138911138623244a083f0801b003439b41f1855e0ab414a8024828307e425c84ed086103ee2528140801b003442281f7122a12f444d88fb122e144c152821f03e2243422b84bf01f6183c2bc859b1d2a08020f8c8f11af903ee152875b1aee1c3a006c80f01f6233c4c18513001a0a940f88249136e12fc32c860f0af2166c441821f0676127c20381711eb9092625a84d503f613b41ea8d7d0c1e15fc2cd85f51106135410f842906820b3c10b41f1896a233c41685b7036e005c2ed8809134207c471689b683e30f546f1896509f6251207dc0fb0a2609243e782a503e2059c25a85e1116e0b9417942498f9e144c1528167096a22dc41f81f91f9a0bcc22a82491c122022179cdb90c12107471085e285cb1154211824905ca24d41c589550ea225da172c53505ca0e2c71284070b5e257a172c933030224c413183fa8493114c211880b12fa14d4124838d13310b3e0c0893283e30a9425a8fcd03e207e4213845508a6176c4298879071621ba0f8cfcd1f1207e4232887a81f71f3c2db80fb03f207ec41f40fb9d463f3425e87f6801b03ec006850d0edd064636f867c81f7003415280fb0a1a045e488899b024a07c207dc00d075a179c2268443055e003475286dd02a6055475a811701f6028400f819103cd07c64bf89c31222266c26384b510fa0c340fc8d9b081e26720d4c1810c1500360068736815b12d471b8e8c801b00343bf845b015a06a46f181f10c520c9c16741f187621b8a056c0e70c52046418f8ed9015a0e3c2ff41a99d4a15ec0458f3d003600640aa8487076100363bf82a506ca06a46f1800d07621c2a006c2c7038e361400689831396245c44189a1136e131c0fc830d08a1003670a84c30c0207c44c08881133e12e40fc830d024a003418341f1898612d4746860f0c12166c20e84e1080e3dac239881683530c94190877f1d4a0a941b2839b07960ddc36983470d6e17e405a81f113061b5c4e589451106259426384b51d1a0b94307859b09c213940d482231b1107c626181f108da08ec48a8e5511c507c626180b5064a0d1c369832106460d940f885770b3e0f5c25a8e8d05e6183c71c83ec87af0c9436c84f110561c2c1c28f8a85e7130c25a85930c1e18242cd841d09c2101c1438f6b05e611cc710881c86ef3a941e5832106461dfc22d82a51e7a07140e38df3029e397408b83770d2e1b543e4846309d612d44058f5f122e25144b2882d07ae13ea167c119015a0b3a3adc60102ce1d6c3f988c08c0323ec48a8601120920a61f6820908f607223bfc77f05491fce30088b68e1f0e2c404463b9dce) (ReplayFast.packedGroup 6 0xae038800b040a005c038845b0a22002c1cd82c7010e02243d880a10e21005e03885110016005c1d58dc71c76055404c82af1eca20ba00bc00b0056199c7bc86d900e214441cd8313002e11f416182bb05f20ce424d8f8b0efa07240df81bd03663d944b48155029e0d6420240179c4a01c41a38191034e04342fc845b02ba02d421f8f6b0f6207d40e784630ae236bc2c08565044a14940ea820b07fa062426287e5100a005c403402b80e2002c01582058756371c03a80c1105d00ae038851107360b2c71282c7010e01c422d87b1011202841a98211056614440ae800b0262071c0aa814f021a16f40d28359057237746c4855b005607dc18f83a3193204a460741f798f60e2466d85b917dd00ae0b08292805307dc1024001805200ac0008c011806134c5b541238d8604341648cf91b12048c66982230a4906d6108810d06a619ec0da81228337066c0d38d1e863f350c1de8d4086230ef413f82791ab90c060fa8d890ae209e413f86bb0a8e17bc60d40cd818e00140fa8d890ae209fc2c0859914522b040668a8e805f28dc50e8a6f14e22ba401742f399ee36245368a6b0ef90bbe22c882f05a50bb61de827918410bae2e985d10a2e107427b82b5913e0d043c8850110210a4e10785b70a090a26014802700022c6c58184d3162d07b634d8211021a3a6414b81ec844b0a245a141ed9b120a4a0dace9906a60434138867b036a147c1c48cd30b0a0de411241db838a073422741b58cf607b20bbcc391722327c0048c92815f0ad41ae407182ee002c1d286f9036a002c1d281db07a205540738071015d0b7e65382d999da04ac5b340318d9e1c8401841db85b205da018c75f03b600c41de8c27025232da018ccfd17f6341c01880291ee90b6600583a5036a0dc41e942d5984604a465642cf9742333c6248ce700123372164c02900562faa110cc4519d22fd4671837f198507fe62481ff19ce2fec0178cec842308841088d710506358a15cc03f007204b45e38ba517823b5c5e5429782c2156414b8520854300a4013800301da2c3a14bc03d0076313c62b8c5509be181214acd4f18e2068c6aa429399a62e5c66d822300720db2097c12f164204ac5f1412f825e04a459d428985122c540958bd8851304bc0948b3084cf066c60441b5836a099c0ae851302aa0e6479e427184e234041408cf284e30a1413f8cf484430a14110426784ce06d4138422399b6137c66f410d85aa043411142719db20772133c1b502a5098e088880084c3112c169422399ca042c0878bf8844309fc1438d6881af035c5d2421185020a246b3420f854a220c41f816710890836107812b194a32441088c3681e30414078420789be14920dac00b074a05de0ae851282e7025403f415d80160bf40ae800b09b20ebc0a981551db219fc073415d8016143c7bb815d01ea0e6c26c83af0a163ebc0aa831308821364277867f086e12c4191832b1f5a09bc16c415d875e054a0a0ced9064a0d7a096c03f00722eda091ccd51732332c6688eee824301cc057411786ce10a2036c3670229002e005806d1b0601b4005881900da002c11681170242048c73285c70b66143408a809b1111048e091850d10e5048e2868115096a0d9c6ce88fd10a9048675a850d075a21cc73285c70b96166c3098d7d022a221425a8df90c32165c42a411780da002c286885e81d7186416485fd084a1f02036c00b00da1fe4005806d01d6045c73486090b86061c28688fe822f045c2868978822f0eb42868eb5131222e4734860f0b3615e408a88ff043e0cec24f8e35080e05c40e5898481d714344ab406d801601b407581170a1a249c1bb8114822f045c2a7822d07760eb428689d7022a098c2338367052e273c1c5830112960b9c23b82711ad5045e75a850d102903ae116800b00da03ac73486090c1e170c732859b022d03ae734860f0c2614642cd85b30af218442f284bd02620eb42868eb5022a131c1b38d9d077e0f042728429059e0ba4175815b0442098c2688345069200f418880eb0a921a4c6ee4117897a143408a83670852230a036c00b05be002c25e822d1cd2183c2cd850d02ed004620382611b1a157a005c00b00222174435886d060e21a2008c00b0022218c03688971c42186c6e68e651bc621da036c00b0022225c116886310b2388431085191af60d9c4494011801608b4008806d022e1edc710861d0c36166c28b8d7d1bc621d443884b50b2e186208bc22d0016004403686870d06225426384b506ce224422c884d1d1a183c30486130b36364428c861909ca0efc1e08121050e06ac175815b0ff616fc79b406d8566219433a8679099a218425a83671ca20efc1e0806d0bfa393c2fd4011845a002c00881171c42186c28b8e8b060e215a08bc85b112a01f625a8e728023139c43286750cf2213c43084cd08aa35dc25a83670fce183c3048e51077e0f042d9859b083a0bbc176815b0c3213946f581ab1e6e1454103820d0b3a045c13383488017002c008807c82430efc27082e3080e1ec203ec997117a264a008c00b00fa39a4304841d00220c7c477409988e6388c0dd893308b602647b58f3d039e0c0c149859080fb39a430485c3120625740c3897b1bc608b4734895d1206265430785790c22168449d82e70542115415c807d092e116c090881f1c0a05c424f821f117d)) (q (ReplayFast.packedGroup 6 0xcb41978209003a017c02d80a70182107c07282110d4a0084762869b077209b419f806f000602f613187ff0155007628982091e7a388c76c808b003a006c00c818f01ca1a6c03180ff083e1a9405c83b9060609b419f83530422000c037c0bd00de1494122821f0f561ea418387a0829f1e2c1cd40bb94f2296c09589fc80ef01dc02b80bb019605da00bc00b002e0eca097ca1f14d604a452840f3839a0ed40ed86ef1f1d02661a7863a80e704541ca87eb02ce1eca00bc017067e01cc5b280e71db204ec04c4073802e002c48e8073064a06442fc80ef8c8e0e5442482350f2d01ce0058017123a144c28484ef0736118418980731db20d640c880f1068e17e406f810d01e6069c097814f01de3ac415d844f05460894105839481df02a41a386d3050a03ba0a7c4d909de1184189832b0a46035434840ef88c21adc16986cb1b5e1b0c0eb8e2e80e7002c00b891d0a26142426c84ef07360c4c1b0817301de03cc039812f88c21b340e7844f1b5e0aac0f380a481df05cc230832f014101ce05c800b1d0608ca00bc00b025e1434249801706a202e43d987c5022a1fa43ea8319030d005e09785090016124c741850d09de073407780fb03b601cc00b8141066903be2498e8301de0b0437280df02833b6405c8232825f002c1db4107834e1b840fa8b290ae2151c24740f384ba12fc19c40f1825e0fe2070c16f096103260c9819500c2181a061c6db051d02f605e8d3280df34e469d8c97175e01bc69b40bd9a6232545d6806f1a5d02ee1eb81a7016601dc0fa81051d4215c205bc6b7165233dc39940af8d3633dc3738ddd0ae215240768c3f0e6a07ca050c35706aa034c348407186260502024c16d1f51002619b8009059d005e15f824c801f0d3c368400b802e002c6d6800e8013352c3af83bd18ee34b40048d52806338fc7cc8194801f003c03880170016054c0aa80f501e63b640738c1301c20f540d380e71e7a0acc22d80bd038a304c3768f1503a211cc4998f8b03de0af416682a7105e15dc3678ea90bd6167c05d87770daa1f0c17a400f801e002c0388017067e04c40738c13038e0f540d3803103a2388c0f7814d0ae2151c60983d5034e18b40ff81a317aa04a461c4031802e003c60983d5034e039c0e3800b00e214440ae81311e2a053c38880010c5a0d6408685b70e4200c417184830c9e012434f81791dfd003e76c800f002e002c19f813116ca02661eb81a701660b7c0fa85710a8e03c403bcc49165e04ac61c400f9db2003c79e814e801f0acc76c800b00e2144400b815d0262053c04481c7038a3c540e8893300ee04641948327069e0d3425083730d3a17ac0cb800f0da22b1c13283e5149229f40828083816e0a2a007c00515661db457e81ef0ae215842ca800f04aa091c54540779e2a24cc76c8f1508b20c4c6c280770936128c1998361058a17b43d8407786263c5423980fb03ca0af416682a7105e0ccc7548499015d01262db83c30ba20bac292841d096a0ad2015c02b0226041c62c402b809214542d8854306d603b463084df18b1005e00b8ed900e21444005802b07360eac0a9402b80e2116c015800b002e0cbc192832d00ee120c16986cb0362020c12786f081073b64038845b05a6053c0a986cb02e210ec05a807f0566036c288815d00160cfc098893304c2016c0728e31003e031426084db06ae05fc1f180290132028429c808303ea15c42a38f01165604ac61a40a196ba326c0958cd88053083c01484ea813319bc05a809901060ef4188815b033608346c486890ce21a5417d865c810709c435981f50ae215bc2ca852b04b22d2c0418c80813301ec1de8091993a04ac5af407b99ae2d1466a8cd319b630fc63d8cc7004e082c0ce8263012101de038801700160cb4015845b064a3b6418982ef05fe0aec064814f00ee16440298e051ec901de158893304de0284057807709461df2015c0171db201c4288800b02a2002c0388017064a3b6418982c7058200ac23d814f1e2a24cc0e386af1b0a17b4057400383ea36242b880031d421a82015c07108b63b643d88f15029d0096131815b0155005e038800b002e120c23f807b0756371c22682ad055e00ac1a380b51ef217e40a98191039e03d40d3802503ea05940b48571044a15940ea820b030900ae03d800b1c7600ac79e871080f701c400b847f090611ec005851102ba0e6c03d829b06420dd404c80b50da6103435b86a90bf21c440c885b70186189c0a6870a8133002c038851100f60dd400b829b073602242f580988313069c13340998e2224cc78a407b80e214441cd82b3002e11fc241800b067e04c40158347016a1b4c333810d0322069c0fa85710a8e01ec04c81dd029a0a842fc8f790da602d400580c31f3624cc70284170bda1bc2061c347018608940d7828c818700f40ea820b10420ba43fe4099834e07d42bb859f05ea1b8414283f880f717e47bc83470262030c0aa814f1c460a2407a835900f6019c1468275044a1b0c410402b801600ac1d58e3b1e7a0552015c071002e11ec288800b07360c4c06f82c11d9e126c0ed401780e2144400580170e2200ac6e38e3b0ee220ba015c017001600ac388836500e2116c288815d07360c847128099126636bc702409985de0b8c71285f9068e14447b280530b2208942db852503aa0efc3f284b705d5) (ReplayFast.packedGroup 6 0xa00fc051009e132a00dc01b14de041451b401b8206043c51e4017854a1ef43ef87dd08aa1f9a004c7ad02ce1f2a001c3510daa14da000c01700020ea4278800b003600241c2801f09263c6c28481db038e0e7c1ef83dd04e605041ed83dd08361db40028253093a1a941a9800b025e037c002802d000603f4080401f802e00241c18385003600041d484f10a0e142400f80230c1606ec20c81cf065e10e407040239db2002c00e80b91bc6002c08a87970fb61fa43df87d10f8a12e4739401f803606442fc800b01dd00760528e850145002600d801700020ea4278800b063a37a428385090046124c00f81db01e60e7c377838700be017475287a51db2007405c818d0011008e6f483a909e2002c07381df1e8610f422682af0fea1b2c011839f0c163eac03c8da11b5e07c402f83ff07d6034a011c0e71db21b2c00580a51d5602e4004401f89e21fd40ed401b8a1a0002007c27705022b92003c2c71dc100060008512800707d46c485710ac200fc01c8007025a035c5b8400180160ee400180171bc60004241847d0ec2003c35a834f1b4a1dc4200805d014e0304073834706423a0c1a885f90322069c19f81010d0a02e40c980b7044a117c105878c801f11f4241848109e2037c09080e701e20644061838509be17e47c585248003002c1dc833f0006005c278800106a2043406f845b001e124c36680e701e20d1c0c880b50da6073c1c28285034e07d40e4857108f616ec7a980c2801f0d440868359067e0d4c00780f1068e06443698285034e07d42b885bb06d20ef402c881b1b11003e1a880df1bc60c6c007831d0f4a3d0c02f82a8801f07140e38e2306a2037c278800b070a076c23d847103960e141a880df06b60d646f184f1001e0cac2b580d50bee3adc07b400f834a0d4c086831b067e094474c821105720a7400f8d89026a07dc7aa86c48003002c1dc8003002e040400d80230d6a003c1ea8c1301ce1b3c0d38493038e3a6c05c86850002362413c82d50441003e22d8de309e2002c1c283230642003c24986cd0db2073c1a58f8b105205ac40180a2801f040419f835301721a14007834703221b4c35b81a70601003e0e381c51d32388c34280b908b6040419f800b001e0094374818901990096342835302020cfc1a5844f0bee11ec238808b0d5a01741808d8903261b242ee83048047005c6f1800b0772000c011831d094d008e00180df002e378c00583b9063613c41c2845b1f16008c2498e590bf203c40c8844f08f6081c061402382020cfc1a980b9004603c41a381910da60a140d3810705120ef434c8d88804702e41a980df1f16040419f800b038e076c23d8471039601540d2802904960d8434284c1004a097c0118195024600c42cc802b028a1f5a018c78d0f3e1e5417d87aa80570ef40158eff05da0a1c13c8129195d00ae7d38c10804b1a1405c83530202019413a85151b12064c0918543004a0a5a014c0b906a6040419f833904220b4417b869b03da06d477f85150a8600963368c5d077a317a00dc3750235003e09f806e8007006c03080e501a2005c18a85130062003c005845b004a1b2c70281cf1e861124192832d065e000c70583b8800713c40308e311db201740728019013a03440628513019202e4054819709e206cc34d848309ba0cfc1aa806f017a07d42ba855d0ade14ac2b885470b8a000c01a80ed02c20c44345402580c2039400c8021032e017403285131db2036c278800b02e207040d8817d035a097c499809d00520c941c2802507ba11c40e4402980ba01941c78303105d009634d80b90152144c499800b070a00a40128055003e001405d82811e5e36242c18aa70372089c55c401f8a2613c43be83b904da084419f8d8900dd006e00b8031001e13c4005801b064a02641dc401b8aae144c22d84f10016007c00d8e23037638140c58f8b1c3212340bf401b8a26007c2ab845b062a3b64278800b003600ac1c786cb077205fc33984bf014100ae18a84f1065e155c22d8ed9001600ac1dc40358d6633c46c4402b814219ca00dc47108b63b64278800b003601240de844f077202941c2833f00ee2d9200fc5570a2613c412485131db2002c00f818f01fe00640158b650772029419f807680573b640c780ff01a203142ab845b062a13c40058385065a0cbc41484b102fe13740e785c5067e0d5c72c8685015202e40a884830cee00ac0fa85710a8e00d405587ff052a1ac400140358cee07d42b685310ae2151c05c868504c600d400180af104a09ec3828469186500ae33b86ab00f600ac04841519cb202e4342843f00de107c13a81510156066c3ff800282a31a1413180030c8a14bc29c84ab0a6503fe2ab845b062a13c407281fd009a121c1c2832d065e20a4258817f09ba0d5c2e4401f88b63b64011801b003e01240de80e5039e018c02d80ff02f60ee4181809f04da097c20f833f016a1a6c05c82d10d4a08440378d8900ab19341f486548063378c00b401d8036007c73d808a801f005c28981c71bc60074007805d00c23bf200ec00b1e7a388c76c80b908b613c41ee847103b63e3c1dc838500b6030426d80e503be007c0188008801f002c2898f3d1c463b6405c845b09e200747a18de908860aa41dc805f01821214064841f097e003c004c05500121e3a00ec5131e7a388c76c80b9064a))) (q (q (ReplayFast.packedGroup 6 0xd9c26383c10702399c1df40859bc61d3403e8758810306643b1850d0eb901ee0dd8fbe80f30b9c16e8617077d019e2bf855080a31bcc37e86630dfe0144304841d099e13fc23586f680a33a3437d404f896a03aa020c04105c9001e0208006809b010429f404b80820c5a021c0670083010403d807900161942020cf790082010c05c8649009a013c02580510a1a195c32981670c9501fe2618fcc80f301e40e1407b8082010c05c40798a1a18e203bc4c9015901d6005872680e31d2c27b406f909601bc43a80710f320cf46ec407180161c52037c1d3112a01bc3048071112501be037871480e316a438a8001071a3a2c42b406f80161074420879880db01b43ef850d0fb501b615287730f5d01ae005805a80d3002c3c1406580da270a030c06100161d12030c7bb10a2018449d850d126d018649c8e690c1210742e788a080bb08f418582290c12186c27a405b8e0e1c34381870102ce1c2202cc4b51d8d0096012870d0c561d0a012c0250e3608ec380401b803608f439d87b480ab1324744403180621cba029c11f0c19000e00180928093000c4064047800602fa022c0031f6900fe0018f8a807b000c069403b80060d5201cc003096100de08f8ede80470e642878022806b14441d340318e3a059c3a44025846e0902011c393004a1444011402f80b6027a012c50f0726009428889e3061e144449340258a2200a428885a9096a00b44738455004900a60148114805b3a3430485c3040100ae4728e6480471d943a380230f0100a609289aa804b24a427988f480471e0c6e88752803f1cfc11b872880371ed411b87a6802f005c2228c8902862e8a00bc44519dd004e3328742800f0e64003400f84f60d0a003c45d0025001639282a48007000c53d8007001e12a400180fb0af60cfc00f80470eda010c0638045006e000c002802d148e2a845738afd0206067c12383f304d21452003c007001e000c002802d04a629ec03582150232005c57e828300361bac16b82990c52030419f806714ba065c0118a470076040c71581628047000c1a88afa8037001c007801b05323b840018005000e085408c801715fa0a0c53d806b005a2acc0af853d158a043c01181ad154200f46c4402387b60f840bf401b8006001c10a800315de046400b8afd14f6003c1ed83dd00362bec7788ae700460b9c00083e680470014123800315de2bf4141806b04aa149c2ca85ab0a5a0bc416d8a171e7a297404b89fe8037000c57e8441087212141e34017800629ec0358005005a269c14d89b5156617ac0cb8ac51542043c01e8d890006001413b827f15ce0254577400f800e000c1e48afa800f12a407d800380060194003801f008e010c25284ad07b60f741b1857b14961b1c35f86c108122c02003c00f00060f6c1ee863f0c7a18c43198007096a35f4262840906ca38da007c0650001001e205801f008e010c1ed83dd0c5e18f43188633081214a2001c01b001e005c0018065094a110421c8025090a0c94015807101ba1db401480068037006c007c065002e000c2528325001e110421c802f090a008a017c00315ee005c03284a5095a00c401a800c8037021403f801a802f000c24e842b00ca000c21c8441002e0094242800f005e01640d68197073605cc3b685a500c100be21c8441002e01940018025090a003c22481ce804b129422080238a16144a007c0c1001d006e0018065088e12b41484017810a000c0328447095a005c03f8290802f071c012800307ba0f6c20d850d010a0194002802d0882112406f829b099601740d786dd00ea079c1cd8053007e14ec0628017026203d4017810100460154066827f1561005e11f8ad0801f000c03282c700ea0e6a001c003064a019400180170002110421c801b090a0254007802b000f10e42208485000a00b412984470892127476c86a5018e290c1798d891552001c51d401b80ca000c0008085009200ac77a8025010a038c002802d1db2276c0118d8914d61ae46ef40178002001412983db07ba106c77c8ab91502175c5698ac9021e005c78e80950ed9005e0358005005a001c5268a65026e377c01c8625029a2862003c03b0d1d000e03280df002e3bc43b68001000a00b42528441095a12bc2548439093a001c03784850006071c063801b14861a8c2a080690ee2033c159851d0a5602044f789ed1d7227aa037cef900b228cc55c8a811592299456981970c6e042c10d400780ca000406f8441089210e40e7806f0daa001c242406f9df22a54389401780ca037c14d84cb07b60f7420d8003035e06c436e80011de20d9425783dd07b6106c0328447095a112421c83e101b2073c0a7825b1e7a3b0c3ab84b307ee060c11f86f50df6005c1c886f680cb0f3c1e680df1db201941e2821d0a22033c39180291df1019606f8ed9078a143c28881530926054c1b7807280ab0014016806b00aa37c46c48a1e80c300140168a7f156e3bfc02ac10900a901660028253094a12b425483db093a1a9a02ac10f1441003e0078004804b00944c681a1150900ae0158f0914f10126002827f05022bb201fca7f1e1e28c2018c4a5095a00c407c803591960d72018caf7094a12b41ee83df06be3d2c525849306de1f32015c113022229ba014ca7f14c204ac5004025931a2a9a011c03d007628e2004c7c700121e82001c4410872) (ReplayFast.packedGroup 6 0xdc25a802d000d0046003803711fe004447a401f929a000c4e840078056378c00f80070052007401b803b022a12d400f8db90c2614643048d9100721c5c47c88fe803f007c014801d008200ec01b8115096a00e403685871221001e02081150052001c3df403b807a00dc22a803b0f7e0106014804e807700dc01e84550052018400f803b0072010404d403d9bc600ae0148979022a007c4cd8037096a00e401e860f0b36045c439401f877600a400f80390a1e01cc3f68115006e010c0b385cf0056186c0018048808700e401b8115096a00a449481fb003a010c721800305c1010611a801d012a1c5a014c041007a18246c887650082242401480390eaa1c5c7d787d48053010401440499f9e2462021c037129a24a422a8e4280830e7417e8512807b00dc6be8e8b1346000c49e403b806e114c4a08003136500e603a83948057015c04d4007806e1f4403e80088007361401c800702f600ac1cb83990006012c043801d00160ecc0ee4003800e00ac1cc8e2504ba12fc19c80391b0a1af401e803b000500f61cc82c1003a00040ee4003800e00ac1cc8e2500721a5c184825d1b0a0214001402b9b0a05ec0208174800f036c01c8e25080e36141c58007082a05c401580370ae60122003cd8502f638940d8825d097e00f41cc8041066604640218006807b36140bd80390716097425f8059007a039418481c7009901667128d850362108426b8512807b00f4277801d0762002c0488a628057219c43988890056217a01dc4750a2500e671485131c4a361425f825d00721af41b28115080e00dc7bb8077072900e61898e41067200ec27784d9007100de3c0806513c623644b6800b0fd200dc11a8926806f01644d48063006e17342aa89c302ae047c0a4808d011e0e7c41b40638a1e018a032cda302290166031892700ca0e5402c839d138613641d48e75106e1fa44b685890f010196005878080b3236402c80638116045202cc0590fd2263c28780631d6a0eb408a8065135225b473285c70b360df4447406380b21fa44b6898f0a1e270c4eb806500c623f403c894a80c7263c03289d712da26a404c830d074216d202cc131124e04541ca87e9131e022c02c811d0f01016602c8837036e13f4047896c80b308d4074839f0c1602340c0814b00ce223202ac20100a1013e005801c8093157c47a8909005623fa022c7f10a1a1fa2004c7c50a1a002201acdb70065007e116801d810200160278511000a007c00e80590f0e1e24044872d002603a402a80208063024c396401f8112007c02d823b099a11b46e0861b003a1cac1148020803f0074395801f01120294010401f804201140278035000a022411b81bb003a12f46bc801f0e3e17a403e80490061013e01a801d0a2500d600e8034808b1cac00ec79b009e014404484ed003a011426a850d022a1d9425a8082808b013c7eb401d803a016c28780050a1a0454022809d0e8d007600e80630a1a1d4a031c04f0112018c028808f077608e40e8833f0a1a04541b385670e8e02a475280a3072e2ef2054c1d11f76176409c4063809e0144044850d0c6a18dc0ac8764809f14343a9850f000a1e6c027877b022a0d9c03e84e90e8e1dd447e8e2500c61d92027c50f000a1e6c75a83ad022a1d942638367009e240432f40a782ce1c9a044c73d011214343a140898e821cfc398808907ea1cba044c73f0cd2008430d85170c3a166c04487391c4a101c0ec40899afa1d02021c08900850296114861b092237b427a40a18a061e1a04fc1a900a1026e6fa88ed11c223ac18388e8812712fc0494011861a36542e385b3009e3a7c04d801080af14442878929022a249c25a8ed10aa623d2007c00f00ae039a02cc78900b21e1a04ec07d0ea5015e0988e6f00ad02664e189a91296263c4b6829f13ad025e02b80991cde025a04ccba100ae2e4473783d8812f04f43164039807a3ce401c40958b1e03a408e8157028d024e2cd857906763e3400c408b9b46278a019c4f709f212242458427006608ba041c1fb046a020a02ac2290afa0152041c30d085e07841868230802719840094063880e013a02fc00b0041011e00585448077008c289403180621d32017c1271d1a009e6cd86090b86078a010c95b03d21c6200ec50f0009006625c8402801f003c0058492801f002c073808b001e0064650802101ca046465b8063190e297c7378c3902060f5c00e81d10276020c1dd83bd008e32c2010c1a7193d003e073800f005e0392007c08b012e32ac0498f511962321c04a8cb7077a039c0688021167a02c452f8e6f1872009c04f809900be0cc4007803b1959025e0458f511962321c04a8cb7077a0a140738b3d016239bc61c8027056e025c04c8f6f0b59026604583d7034e328204bccb1196e0a1417a409581260f240004093811632e201dc03b04d5024602982191211022e073808b1cde0534340408b81162d94065813b05b2204c048854b0aea0f5c05981f48123069c1eb408b965e04ac624404d809a3e8a042c4ef0a2500163b780050be5016625a808501221864203808b00b1024625a85fd1b9a145c04887691c9a177a048c5fd0a2e35dc6f1874c810b0c34042876881171154229874d1c4a1de202cc4b51b72131c1b3860f0b660d1425a8db9098e0d9c02c860f0b3613940d586130a3216cc321864104fa)) (q (ReplayFast.packedGroup 4 0x1caa001c01100121e743d5800d1cd2183c2bc800302e200643f74003801a00243ce87ab0f7212f40388793003a00243d5800d0f721e7425e80710f2606ec0f580090f5600343dc879d097a01c43c9849300050026006802b097a13dc304841d00120c1c00d8d8e805701bc00683070011000e03d8002805320bc00140279266000a00fc03f000500762398002802b116c00140118a1a000a006c7a30089001e09880468007003400380270006007400880150051000e003800d0262009c001801f125218242e18d910fda08aa014c4f9006d0076003800d024e007401b4027801a001c01b873d024e00760138032802300dc2298455002237d200ac6090b8639aa001c015001a04c41ca8007006e173c30d8d990a2e1d1c6be80030ee900560068131072a133c12180070a3600da006c01500161d4c006850f000e00dc00e87b30fd637443df80030fc2114c25d809e803b00a401b8007022a154c30d85171b9a12d46e8801d0402029a00ec01d006d00a62878068803f00dc6be8e8b003d003600680150a2600a47d7806a8053005401b8115001612d404480710e4d00766be89190006026a00ac0150f6600dc00384f70c12170c02a4015802a00da006c00d0fa201443d98037000e014c01a8ef28023000c48c400d8a26003400e81150022) (q (ReplayFast.packedGroup 3 0x400380050006008c007400d8002001a005ced9026500262498016800f00140018089004207e40058011001212f4003805d005e1e1a003c767000e1da2005c0110112008400280090006002c3b5805a8017008400280030112002402e8787097a13c404481f90006004c39682290992087c2be85fd0426138c00f8181080e0abc12b8f510051001e11e807e800b002c02f8011001a016c0448005004e1cac3a78181002a183c30485790afe1074003872d0aa61ca2003c4bd03f2211c3c384c9043e085c0038202802b39a4395400d802a1cac04481d1004a17c46f786230c2a162c0508d7d1f8200c43bc40098022) (ReplayFast.packedGroup 1 0xa000c0008009000200142498007001a008c04b80028003001c00280030002002c0ee4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18410 : (runProg 6 (evenMask 217) (s18410,get4 s18410 0) p18410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h86 h91 h94 h96 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18410 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5216 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1310 u30 30),(R Z6018 u47 47),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2660,(R Z7083 u88 88),Z2660,Z2660⟩,Z3861⟩,⟨⟨Z250,(R (R Z5401 u90 90) u126 126),Z250,Z250⟩,⟨(R u4 Z1833 4),(R Z6342 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2899 128),(R (R Z7299 u77 77) u80 80),(R u128 Z2899 128),(R u128 Z2899 128)⟩,(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u4 Z548 4),(R (R Z5557 u93 93) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z2077 u103 103),(R Z6702 u47 47),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z3233 u64 64),(R Z7474 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4769 u78 78) u91 91)⟩,⟨⟨Z917,(R Z5800 u126 126),Z917,Z917⟩,⟨(R Z2321 u47 47),Z6910,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3583,(R (R (R Z4899 u56 56) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5288 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1409,(R Z6126 u92 92),Z1409,Z1409⟩,⟨(R Z2717 u124 124),Z7153,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3885⟩,⟨⟨(R Z330 u103 103),(R Z5445 u91 91),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u53 Z1874 53),(R Z6434 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2934 121),(R (R (R Z7349 u46 46) u77 77) u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4398 u93 93)⟩,⟨⟨Z605,(R (R Z5579 u93 93) u126 126),Z605,Z605⟩,⟨(R u106 Z2173 106),Z6743,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3353,(R Z7586 u92 92),Z3353,Z3353⟩,(R (R Z4804 u78 78) u91 91)⟩,⟨⟨(R u4 Z982 4),Z5822,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2431,(R (R Z6942 u46 46) u80 80),Z2431,Z2431⟩,Z3675,(R (R Z4955 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5324 u90 90) u91 91) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1571,Z6202,Z1571,Z1571⟩,⟨(R u117 Z2742 117),(R (R Z7191 u80 80) u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4045 u78 78)⟩,⟨⟨(R u68 Z373 68),(R Z5481 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1959,(R Z6510 u92 92),Z1959,Z1959⟩,⟨Z2999,(R (R Z7402 u80 80) u95 95),Z2999,Z2999⟩,Z4604⟩,⟨⟨Z717,(R Z5689 u56 56),Z717,Z717⟩,⟨Z2193,(R Z6777 u77 77),Z2193,Z2193⟩,⟨Z3418,(R Z7661 u88 88),Z3418,Z3418⟩,(R (R (R Z4824 u78 78) u93 93) u126 126)⟩,⟨⟨(R u94 (R u86 Z1107 86) 94),(R (R Z5847 u56 56) u124 124),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7009,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3732,(R Z5000 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1765,(R (R Z6282 u47 47) u77 77),Z1765,Z1765⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7236 u88 88),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z4206⟩,⟨⟨(R Z464 u42 42),(R (R Z5521 u93 93) u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z2003 u47 47),Z6622,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3073 u64 64),(R (R (R Z7435 u80 80) u92 92) u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4690⟩,⟨⟨(R Z783 u32 32),(R (R Z5734 u56 56) u103 103),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2239,(R (R Z6825 u46 46) u88 88),Z2239,Z2239⟩,⟨Z3491,(R Z7800 u47 47),Z3491,Z3491⟩,(R (R Z4874 u78 78) u126 126)⟩,⟨⟨Z1153,(R (R Z5870 u56 56) u124 124),Z1153,Z1153⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7062 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3786,(R Z5043 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5228 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1344,(R Z6042 u80 80),Z1344,Z1344⟩,⟨Z2668,(R Z7096 u92 92),Z2668,Z2668⟩,Z3873⟩,⟨⟨(R u86 Z270 86),(R (R Z5408 u56 56) u90 90),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u4 Z1838 4),Z6370,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2917 57),(R (R (R Z7304 u47 47) u77 77) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4313 u91 91) u93 93)⟩,⟨⟨(R u4 Z557 4),(R (R Z5562 u56 56) u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z2081 u103 103),(R Z6719 u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z3245 128),(R (R (R Z7483 u46 46) u47 47) u80 80),(R u128 Z3245 128),(R u128 Z3245 128)⟩,(R (R Z4781 u78 78) u124 124)⟩,⟨⟨Z942,(R Z5807 u56 56),Z942,Z942⟩,⟨Z2342,(R Z6919 u77 77),Z2342,Z2342⟩,Z3591,(R (R Z4903 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5295 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1469 u30 30),Z6146,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u53 Z2726 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z3987 u78 78) u90 90)⟩,⟨⟨(R u4 Z335 4),(R Z5453 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1905 117),(R (R Z6458 u88 88) u95 95),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2939 121),(R (R (R Z7367 u47 47) u77 77) u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4470 u103 103)⟩,⟨⟨Z653,(R (R Z5583 u56 56) u93 93),Z653,Z653⟩,⟨(R u106 Z2178 106),(R Z6749 u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3372,(R Z7615 u47 47),Z3372,Z3372⟩,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨(R u4 Z989 4),(R (R Z5833 u56 56) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2439,Z6964,Z2439,Z2439⟩,Z3686,(R (R Z4964 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5336 u56 56) u90 90) u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u1 Z1672 1),(R Z6220 u46 46),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2748 117),(R (R Z7198 u46 46) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u1 Z392 1),(R (R Z5490 u56 56) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1966,(R Z6526 u92 92),Z1966,Z1966⟩,⟨(R u57 Z3003 57),(R (R Z7412 u80 80) u92 92),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4622⟩,⟨⟨(R Z729 u47 47),(R (R Z5702 u56 56) u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z2214 u47 47),(R (R Z6784 u80 80) u95 95),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3427,(R (R Z7674 u46 46) u88 88),Z3427,Z3427⟩,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u94 (R u86 Z1120 86) 94),(R Z5851 u124 124),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R u128 Z2486 128),(R Z7018 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3738,(R (R Z5010 u103 103) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z5387 u90 90) u124 124),Z175,Z175⟩,⟨Z1789,(R Z6298 u80 80),Z1789,Z1789⟩,⟨(R u53 Z2819 53),(R Z7260 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4230⟩,⟨⟨Z512,(R (R Z5529 u93 93) u124 124),Z512,Z512⟩,⟨Z2035,(R Z6642 u47 47),Z2035,Z2035⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7454 u80 80) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4714 u56 56) u126 126)⟩,⟨⟨(R u65 Z840 65),(R (R Z5745 u103 103) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2264 u42 42),(R (R Z6878 u46 46) u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3505,Z7810,Z3505,Z3505⟩,(R Z4882 u78 78)⟩,⟨⟨(R Z1178 u88 88),Z5958,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2585,(R Z7066 u77 77),Z2585,Z2585⟩,Z3800,(R (R Z5052 u56 56) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5233 u93 93) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,Z6074,Z1358,Z1358⟩,⟨(R Z2689 u56 56),(R Z7113 u88 88),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3877⟩,⟨⟨Z302,(R (R Z5414 u56 56) u90 90),Z302,Z302⟩,⟨(R u68 Z1854 68),(R Z6386 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2922 57),(R Z7327 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z564 4),(R (R Z5568 u56 56) u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z2099 57),(R Z6733 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7513 u92 92) u95 95),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩,(R (R (R Z4785 u78 78) u90 90) u93 93)⟩,⟨⟨(R Z967 u91 91),(R Z5813 u56 56),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2347 u77 77),(R (R Z6928 u46 46) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3596,(R Z4933 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5302,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1473,(R Z6158 u47 47),Z1473,Z1473⟩,⟨(R u53 Z2732 53),(R (R Z7179 u77 77) u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4028 u78 78)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1919 u103 103),(R Z6470 u88 88),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2945 121),(R (R Z7384 u46 46) u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4502 u124 124)⟩,⟨⟨Z705,(R Z5656 u103 103),Z705,Z705⟩,⟨(R u106 Z2182 106),(R Z6766 u77 77),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3382,(R (R Z7636 u88 88) u92 92),Z3382,Z3382⟩,(R (R (R Z4815 u78 78) u93 93) u103 103)⟩,⟨⟨(R u68 Z1012 68),(R Z5837 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2448 u103 103),(R Z6976 u88 88),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3696,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5354 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1706,(R (R Z6246 u77 77) u88 88),Z1706,Z1706⟩,⟨Z2753,Z7220,Z2753,Z2753⟩,(R Z4108 u56 56)⟩,⟨⟨(R u65 Z421 65),(R (R Z5495 u56 56) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1972,(R (R Z6590 u47 47) u95 95),Z1972,Z1972⟩,⟨(R u57 Z3013 57),(R Z7421 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4650⟩,⟨⟨(R (R Z753 u77 77) u80 80),(R Z5706 u124 124),(R (R Z753 u77 77) u80 80),(R (R Z753 u77 77) u80 80)⟩,⟨Z2222,(R (R Z6789 u46 46) u80 80),Z2222,Z2222⟩,⟨Z3463,(R (R Z7719 u46 46) u92 92),Z3463,Z3463⟩,(R (R Z4854 u78 78) u103 103)⟩,⟨⟨Z1129,(R Z5859 u56 56),Z1129,Z1129⟩,⟨(R u128 Z2497 128),(R Z7038 u80 80),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3758,(R Z5025 u56 56)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5391 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1816 u103 103),(R (R Z6314 u80 80) u95 95),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2833 117),Z7267,(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4253 u90 90) u91 91)⟩,⟨⟨Z518,(R (R Z5535 u93 93) u103 103),Z518,Z518⟩,⟨(R Z2053 u56 56),(R Z6662 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7461 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R Z4734 u78 78)⟩,⟨⟨Z864,(R (R (R Z5750 u103 103) u124 124) u126 126),Z864,Z864⟩,⟨(R u106 Z2269 106),Z6894,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3547,Z7835,Z3547,Z3547⟩,(R (R Z4886 u78 78) u124 124)⟩,⟨⟨(R (R (R Z1206 u22 22) u32 32) u56 56),Z5974,(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩,⟨Z2611,(R (R Z7071 u80 80) u92 92),Z2611,Z2611⟩,Z3830,(R Z5056 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5266 u103 103) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1367,Z6094,Z1367,Z1367⟩,⟨Z2705,(R (R Z7141 u46 46) u95 95),Z2705,Z2705⟩,Z3881⟩,⟨⟨Z315,(R (R (R Z5420 u91 91) u93 93) u103 103),Z315,Z315⟩,⟨(R u68 Z1862 68),(R Z6406 u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2930 121),(R (R Z7336 u77 77) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4367 u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R Z5573 u56 56) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6737 u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3337,(R Z7576 u88 88),Z3337,Z3337⟩,(R (R Z4798 u78 78) u90 90)⟩,⟨⟨(R u4 Z973 4),Z5817,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2385 106),(R (R Z6937 u80 80) u95 95),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3635,(R (R Z4949 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5310 u124 124) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1567,Z6182,Z1567,Z1567⟩,⟨(R u117 Z2738 117),(R (R Z7184 u46 46) u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4036 u56 56) u78 78)⟩,⟨⟨(R u4 Z352 4),(R (R Z5477 u56 56) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1948 u46 46),(R Z6486 u88 88),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2950 57),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4538 u56 56) u103 103)⟩,⟨⟨Z710,(R Z5678 u126 126),Z710,Z710⟩,⟨(R u106 Z2186 106),(R Z6773 u77 77),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3412,(R (R Z7653 u88 88) u95 95),Z3412,Z3412⟩,(R (R Z4820 u78 78) u93 93)⟩,⟨⟨(R u53 Z1043 53),(R Z5843 u56 56),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2452 u103 103),(R Z6986 u92 92),(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3726,(R Z4978 u93 93)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5361 u90 90) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1738 u42 42),(R Z6270 u77 77),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2782 117),(R (R Z7227 u88 88) u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4120⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5504 u56 56) u91 91) u126 126),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1976,Z6610,Z1976,Z1976⟩,⟨(R u121 Z3037 121),(R (R Z7428 u80 80) u88 88),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4678 u56 56)⟩,⟨⟨Z765,(R (R Z5722 u103 103) u124 124),Z765,Z765⟩,⟨Z2233,(R Z6809 u95 95),Z2233,Z2233⟩,⟨Z3471,(R Z7780 u95 95),Z3471,Z3471⟩,(R (R Z4858 u78 78) u103 103)⟩,⟨⟨Z1136,(R Z5865 u56 56),Z1136,Z1136⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7055 u77 77),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3763,Z5037⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5397 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z1825 4),(R Z6330 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2847 117),(R (R Z7294 u77 77) u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4271 u90 90) u103 103)⟩,⟨⟨Z541,(R (R (R Z5540 u93 93) u103 103) u126 126),Z541,Z541⟩,⟨Z2068,Z6682,Z2068,Z2068⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7468 u80 80),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,(R (R Z4747 u56 56) u78 78)⟩,⟨⟨(R u86 Z891 86),(R Z5792 u56 56),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6902 u80 80),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3566,(R Z4893 u78 78)⟩,⟨⟨(R u57 Z1242 57),Z6002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2637,(R Z7077 u80 80),Z2637,Z2637⟩,Z3854,(R (R Z5206 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5219 u91 91) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1311 u30 30),Z6022,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2661,(R Z7086 u95 95),Z2661,Z2661⟩,Z3863⟩,⟨⟨(R Z251 u22 22),(R Z5402 u90 90),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u4 Z1834 4),(R Z6354 u88 88),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u128 Z2902 128),(R (R Z7301 u77 77) u80 80),(R u128 Z2902 128),(R u128 Z2902 128)⟩,(R Z4309 u90 90)⟩,⟨⟨(R u4 Z551 4),(R Z5558 u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z2078 u103 103),Z6713,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7475 u46 46) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R (R Z4770 u78 78) u93 93)⟩,⟨⟨Z935,Z5801,Z935,Z935⟩,⟨Z2322,(R Z6913 u46 46),Z2322,Z2322⟩,Z3585,(R (R Z4900 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5290 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1410,(R Z6134 u95 95),Z1410,Z1410⟩,⟨(R u53 Z2721 53),(R Z7154 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3886⟩,⟨⟨(R Z332 u103 103),(R Z5447 u91 91),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u53 Z1879 53),(R Z6438 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2935 121),(R (R Z7364 u77 77) u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4406 u56 56) u93 93)⟩,⟨⟨Z607,(R Z5580 u93 93),Z607,Z607⟩,⟨(R u106 Z2174 106),(R Z6744 u46 46),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3355,(R Z7599 u95 95),Z3355,Z3355⟩,(R (R Z4805 u78 78) u91 91)⟩,⟨⟨(R u4 Z984 4),(R Z5824 u56 56),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2433,(R (R Z6943 u47 47) u80 80),Z2433,Z2433⟩,Z3680,(R Z4959 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5326 u90 90) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1572,Z6206,Z1572,Z1572⟩,⟨(R u117 Z2744 117),(R (R Z7193 u80 80) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4047 u78 78)⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R Z5484 u56 56) u91 91),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1961,(R Z6514 u92 92),Z1961,Z1961⟩,⟨(R u57 Z3000 57),(R Z7404 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4606 u56 56)⟩,⟨⟨Z719,(R Z5690 u124 124),Z719,Z719⟩,⟨Z2198,(R Z6780 u80 80),Z2198,Z2198⟩,⟨Z3422,(R Z7662 u88 88),Z3422,Z3422⟩,(R (R Z4825 u78 78) u93 93)⟩,⟨⟨(R u86 Z1108 86),(R (R Z5848 u56 56) u126 126),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7013 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3733,(R Z5006 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1782,(R (R Z6284 u47 47) u77 77),Z1782,Z1782⟩,⟨Z2806,(R Z7242 u92 92),Z2806,Z2806⟩,(R Z4210 u103 103)⟩,⟨⟨(R Z466 u42 42),(R Z5525 u93 93),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z2030,Z6630,Z2030,Z2030⟩,⟨(R Z3074 u64 64),(R (R Z7437 u80 80) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4692⟩,⟨⟨(R Z784 u32 32),(R (R Z5735 u103 103) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2241,(R Z6834 u92 92),Z2241,Z2241⟩,⟨Z3495,Z7803,Z3495,Z3495⟩,(R Z4875 u78 78)⟩,⟨⟨Z1155,(R (R Z5871 u56 56) u126 126),Z1155,Z1155⟩,⟨Z2560,(R Z7063 u77 77),Z2560,Z2560⟩,Z3787,(R Z5047 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5229 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1346,Z6050,Z1346,Z1346⟩,⟨Z2669,(R Z7098 u95 95),Z2669,Z2669⟩,Z3874⟩,⟨⟨(R Z276 u78 78),(R Z5411 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u68 Z1848 68),Z6374,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2918 57),(R (R Z7305 u77 77) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R u4 Z560 4),(R (R Z5564 u93 93) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2083,(R Z6722 u95 95),Z2083,Z2083⟩,⟨(R Z3263 u95 95),(R (R Z7484 u46 46) u80 80),(R Z3263 u95 95),(R Z3263 u95 95)⟩,(R (R Z4782 u78 78) u126 126)⟩,⟨⟨Z956,Z5810,Z956,Z956⟩,⟨(R Z2344 u77 77),(R (R Z6920 u77 77) u88 88),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3593,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5296 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1470 u30 30),Z6150,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u53 Z2728 53),(R Z7168 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u4 Z339 4),(R (R Z5455 u91 91) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 Z1907 117),(R Z6462 u88 88),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2941 121),(R (R Z7373 u46 46) u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4486⟩,⟨⟨Z654,(R (R (R Z5584 u93 93) u124 124) u126 126),Z654,Z654⟩,⟨(R u106 Z2179 106),Z6758,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3373,(R Z7619 u46 46),Z3373,Z3373⟩,(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨(R u4 Z990 4),(R Z5834 u56 56),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2440,(R Z6967 u46 46),Z2440,Z2440⟩,Z3690,(R Z4965 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5337 u90 90) u93 93) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u65 Z1689 65),(R Z6222 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2749 117),(R (R Z7199 u47 47) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u1 Z398 1),(R (R Z5491 u91 91) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1968,(R Z6570 u95 95),Z1968,Z1968⟩,⟨(R u57 Z3010 57),(R (R Z7414 u80 80) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4634 u56 56)⟩,⟨⟨(R Z731 u47 47),(R (R Z5703 u56 56) u126 126),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z2216,(R Z6785 u80 80),Z2216,Z2216⟩,⟨Z3428,(R (R Z7678 u46 46) u88 88),Z3428,Z3428⟩,(R (R Z4847 u78 78) u126 126)⟩,⟨⟨(R u86 Z1121 86),(R Z5852 u126 126),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2491,Z7020,Z2491,Z2491⟩,Z3739,(R Z5011 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5388 u90 90) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1813 u103 103),(R (R Z6302 u80 80) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2820 53),(R (R Z7261 u46 46) u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4238 u56 56)⟩,⟨⟨Z514,(R (R Z5530 u93 93) u126 126),Z514,Z514⟩,⟨Z2039,Z6646,Z2039,Z2039⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7456 u80 80) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4718 u56 56)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5747 u56 56) u103 103) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2266 u42 42),Z6887,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3540,(R Z7820 u47 47),Z3540,Z3540⟩,(R Z4883 u78 78)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),Z5962,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2601,(R Z7068 u80 80),Z2601,Z2601⟩,Z3801,(R Z5053 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5234 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1363,Z6078,Z1363,Z1363⟩,⟨Z2693,(R (R Z7114 u46 46) u88 88),Z2693,Z2693⟩,Z3878⟩,⟨⟨Z303,(R (R (R Z5415 u90 90) u124 124) u126 126),Z303,Z303⟩,⟨(R u68 Z1857 68),(R Z6388 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2927 57),(R (R Z7328 u46 46) u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4361 u91 91) u126 126)⟩,⟨⟨(R u4 Z566 4),(R (R Z5569 u93 93) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6734,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7520 u92 92),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,(R (R (R Z4795 u56 56) u78 78) u90 90)⟩,⟨⟨(R Z968 u91 91),(R (R Z5814 u124 124) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2375 106),(R (R Z6929 u47 47) u77 77),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3613,Z4936⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5306,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1564,Z6162,Z1564,Z1564⟩,⟨(R u53 Z2735 53),(R Z7181 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1924,(R (R Z6478 u46 46) u88 88),Z1924,Z1924⟩,⟨Z2946,(R (R Z7385 u47 47) u77 77),Z2946,Z2946⟩,(R Z4518 u103 103)⟩,⟨⟨Z706,(R (R Z5661 u103 103) u126 126),Z706,Z706⟩,⟨(R u106 Z2183 106),(R (R Z6767 u77 77) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3384,(R (R Z7637 u88 88) u92 92),Z3384,Z3384⟩,(R (R Z4817 u78 78) u93 93)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z5839 u56 56),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2449 u103 103),(R Z6977 u88 88),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3719,(R (R Z4975 u56 56) u93 93)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5356 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1712,(R (R Z6250 u77 77) u92 92),Z1712,Z1712⟩,⟨(R u53 Z2758 53),Z7221,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4112 u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z5498 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1973,(R Z6594 u95 95),Z1973,Z1973⟩,⟨(R u57 Z3014 57),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4658 u56 56)⟩,⟨⟨(R (R (R Z754 u77 77) u80 80) u95 95),(R Z5707 u126 126),(R (R (R Z754 u77 77) u80 80) u95 95),(R (R (R Z754 u77 77) u80 80) u95 95)⟩,⟨Z2224,(R (R Z6790 u47 47) u80 80),Z2224,Z2224⟩,⟨Z3465,(R (R Z7723 u46 46) u92 92),Z3465,Z3465⟩,(R (R (R Z4855 u56 56) u78 78) u103 103)⟩,⟨⟨Z1130,(R Z5862 u126 126),Z1130,Z1130⟩,⟨(R Z2502 u80 80),(R Z7042 u92 92),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3759,(R Z5026 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5393 u56 56) u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1817 u103 103),(R Z6318 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2836 117),(R Z7274 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4266 u90 90)⟩,⟨⟨Z526,(R (R Z5537 u93 93) u103 103),Z526,Z526⟩,⟨(R Z2055 u56 56),Z6666,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7462 u80 80),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z873,(R (R Z5751 u103 103) u124 124),Z873,Z873⟩,⟨(R u106 Z2270 106),Z6895,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3548,(R (R Z7837 u46 46) u47 47),Z3548,Z3548⟩,(R Z4888 u78 78)⟩,⟨⟨(R (R Z1207 u32 32) u56 56),(R Z5982 u88 88),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2623,(R (R Z7073 u80 80) u95 95),Z2623,Z2623⟩,Z3833,(R (R Z5193 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5267 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1396,(R Z6106 u77 77),Z1396,Z1396⟩,⟨(R Z2713 u124 124),Z7145,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3882⟩,⟨⟨Z321,(R (R Z5424 u91 91) u93 93),Z321,Z321⟩,⟨(R u68 Z1864 68),(R Z6414 u95 95),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2931 121),(R (R Z7337 u77 77) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4374 u93 93)⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5576 u93 93),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u121 Z2121 121),(R Z6739 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,(R Z7581 u92 92),Z3341,Z3341⟩,(R (R (R Z4799 u78 78) u91 91) u93 93)⟩,⟨⟨(R u4 Z976 4),(R Z5819 u56 56),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6939 u80 80),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3641,(R (R Z4950 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5311 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1568,(R Z6186 u88 88),Z1568,Z1568⟩,⟨(R u117 Z2739 117),(R (R Z7185 u47 47) u77 77),(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R (R Z4039 u78 78) u124 124)⟩,⟨⟨(R u4 Z353 4),(R (R Z5478 u91 91) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1952,(R (R Z6498 u92 92) u95 95),Z1952,Z1952⟩,⟨(R u57 Z2951 57),(R (R Z7393 u46 46) u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4542 u103 103) u124 124)⟩,⟨⟨Z711,Z5679,Z711,Z711⟩,⟨(R u106 Z2187 106),(R Z6774 u77 77),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3413,(R (R Z7654 u88 88) u95 95),Z3413,Z3413⟩,(R (R Z4821 u78 78) u93 93)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5844 u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2454,(R Z7004 u95 95),Z2454,Z2454⟩,Z3727,Z4993⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5362 u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u106 Z1743 106),(R Z6274 u77 77),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7229 u88 88) u95 95),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R Z4190 u90 90)⟩,⟨⟨Z440,(R (R Z5505 u56 56) u91 91),Z440,Z440⟩,⟨Z1984,(R Z6614 u46 46),Z1984,Z1984⟩,⟨(R u121 Z3039 121),(R (R Z7429 u80 80) u88 88),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4681 u124 124)⟩,⟨⟨Z771,(R (R Z5723 u103 103) u126 126),Z771,Z771⟩,⟨Z2234,Z6813,Z2234,Z2234⟩,⟨Z3472,Z7797,Z3472,Z3472⟩,(R Z4871 u78 78)⟩,⟨⟨Z1137,(R Z5867 u124 124),Z1137,Z1137⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7056 u77 77) u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3778,(R Z5038 u56 56)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z5398 u90 90),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u4 Z1827 4),(R (R Z6334 u46 46) u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2890 128),(R (R (R Z7295 u77 77) u80 80) u88 88),(R u128 Z2890 128),(R u128 Z2890 128)⟩,(R Z4282 u90 90)⟩,⟨⟨(R Z543 u91 91),(R Z5552 u93 93),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z2070,(R (R Z6690 u46 46) u47 47),Z2070,Z2070⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7469 u80 80),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,(R (R Z4748 u78 78) u124 124)⟩,⟨⟨(R u86 Z897 86),Z5795,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6904,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3570,(R (R Z4894 u56 56) u78 78)⟩,⟨⟨(R u57 Z1248 57),Z6006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2639,(R (R Z7078 u46 46) u80 80),Z2639,Z2639⟩,Z3858,(R Z5207 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5220 u91 91) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1313 u30 30),Z6034,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2665,Z7087,Z2665,Z2665⟩,Z3866⟩,⟨⟨(R Z254 u22 22),(R (R Z5404 u56 56) u90 90),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u4 Z1836 4),(R Z6358 u92 92),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2908 u88 88),(R (R Z7302 u77 77) u80 80),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4310 u90 90)⟩,⟨⟨(R u4 Z554 4),(R Z5559 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z2079 u103 103),(R Z6716 u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7477 u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,(R (R Z4773 u78 78) u103 103)⟩,⟨⟨Z938,(R Z5803 u56 56),Z938,Z938⟩,⟨Z2323,(R Z6914 u47 47),Z2323,Z2323⟩,Z3586,(R (R (R Z4901 u78 78) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5291,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1415 u32 32),Z6138,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u53 Z2724 53),(R Z7159 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z3975 u78 78)⟩,⟨⟨(R Z333 u103 103),(R (R Z5450 u56 56) u91 91),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u53 Z1885 53),Z6442,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2936 121),(R (R Z7365 u77 77) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4414 u93 93) u126 126)⟩,⟨⟨Z609,(R (R (R Z5581 u56 56) u93 93) u124 124),Z609,Z609⟩,⟨(R u106 Z2175 106),(R Z6745 u47 47),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3357,(R (R Z7601 u46 46) u95 95),Z3357,Z3357⟩,(R (R Z4806 u78 78) u91 91)⟩,⟨⟨(R u4 Z986 4),Z5827,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2434,Z6952,Z2434,Z2434⟩,Z3682,(R (R Z4962 u56 56) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5333 u90 90) u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1573,Z6214,Z1573,Z1573⟩,⟨(R u117 Z2745 117),(R Z7195 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4048 u78 78)⟩,⟨⟨Z387,(R Z5487 u91 91),Z387,Z387⟩,⟨Z1963,(R (R Z6518 u46 46) u92 92),Z1963,Z1963⟩,⟨(R u57 Z3001 57),(R (R Z7407 u46 46) u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4610 u124 124)⟩,⟨⟨Z722,Z5692,Z722,Z722⟩,⟨(R Z2210 u47 47),(R (R Z6781 u80 80) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3424,(R Z7665 u88 88),Z3424,Z3424⟩,(R Z4840 u78 78)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R Z5849 u56 56),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u128 Z2483 128),Z7014,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3735,(R (R Z5008 u56 56) u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5372 u90 90) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1787,(R Z6286 u77 77),Z1787,Z1787⟩,⟨(R u53 Z2817 53),(R Z7243 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4222⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5527 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z2031,Z6634,Z2031,Z2031⟩,⟨(R Z3075 u64 64),(R (R Z7439 u80 80) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4697 u124 124)⟩,⟨⟨Z811,(R Z5737 u103 103),Z811,Z811⟩,⟨Z2242,(R (R Z6835 u46 46) u92 92),Z2242,Z2242⟩,⟨Z3501,(R Z7805 u47 47),Z3501,Z3501⟩,(R (R Z4879 u56 56) u78 78)⟩,⟨⟨Z1174,(R (R Z5872 u124 124) u126 126),Z1174,Z1174⟩,⟨Z2576,(R (R Z7064 u46 46) u77 77),Z2576,Z2576⟩,Z3789,(R Z5048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5230 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1347,(R Z6054 u88 88),Z1347,Z1347⟩,⟨Z2675,Z7101,Z2675,Z2675⟩,Z3875⟩,⟨⟨Z281,(R (R (R Z5412 u56 56) u90 90) u124 124),Z281,Z281⟩,⟨(R u68 Z1851 68),Z6377,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2920 57),(R (R Z7321 u77 77) u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4327 u91 91) u103 103)⟩,⟨⟨(R u4 Z561 4),(R Z5566 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z2095 57),(R Z6728 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z7501 u88 88) u92 92),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩,(R Z4783 u78 78)⟩,⟨⟨(R Z964 u91 91),(R (R Z5811 u56 56) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2345 u77 77),(R (R Z6923 u77 77) u95 95),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3594,(R Z4922 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5297,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1471 u30 30),(R Z6154 u46 46),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u53 Z2729 53),(R (R Z7173 u77 77) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z3996 u78 78) u93 93)⟩,⟨⟨(R u4 Z340 4),(R (R Z5457 u91 91) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u117 Z1914 117),(R Z6466 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2942 121),(R (R Z7379 u46 46) u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4490⟩,⟨⟨Z657,(R (R Z5585 u93 93) u124 124),Z657,Z657⟩,⟨(R u106 Z2180 106),Z6759,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3375,(R Z7623 u46 46),Z3375,Z3375⟩,(R (R Z4812 u78 78) u91 91)⟩,⟨⟨(R u68 Z999 68),(R (R Z5835 u124 124) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2443,(R (R Z6971 u88 88) u92 92),Z2443,Z2443⟩,Z3691,(R (R Z4968 u93 93) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5339 u90 90) u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u65 Z1692 65),Z6226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),Z7207,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4097⟩,⟨⟨(R u1 Z401 1),(R (R Z5492 u91 91) u126 126),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1969,(R Z6574 u95 95),Z1969,Z1969⟩,⟨(R u57 Z3011 57),(R Z7418 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4638 u124 124)⟩,⟨⟨Z749,(R Z5704 u56 56),Z749,Z749⟩,⟨Z2220,(R Z6787 u80 80),Z2220,Z2220⟩,⟨Z3430,(R (R Z7699 u92 92) u95 95),Z3430,Z3430⟩,(R Z4848 u78 78)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),Z5856,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u128 Z2492 128),(R Z7023 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3741,Z5022⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5389 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1814 u103 103),(R (R Z6304 u80 80) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2821 53),(R (R Z7262 u47 47) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4246 u126 126)⟩,⟨⟨Z515,(R Z5531 u93 93),Z515,Z515⟩,⟨Z2041,Z6654,Z2041,Z2041⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5748 u56 56) u103 103) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2267,Z6888,Z2267,Z2267⟩,⟨Z3545,Z7825,Z3545,Z3545⟩,(R Z4884 u78 78)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R Z5966 u77 77),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2607,(R Z7069 u80 80),Z2607,Z2607⟩,Z3806,(R (R Z5054 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5256 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1364,Z6082,Z1364,Z1364⟩,⟨Z2695,(R Z7123 u92 92),Z2695,Z2695⟩,Z3879⟩,⟨⟨Z304,(R (R Z5416 u90 90) u124 124),Z304,Z304⟩,⟨(R u68 Z1859 68),Z6394,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2928 57),(R (R (R Z7332 u77 77) u88 88) u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4365 u91 91)⟩,⟨⟨(R u68 Z574 68),(R (R Z5570 u93 93) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6735,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3319,(R (R Z7567 u88 88) u92 92),Z3319,Z3319⟩,(R (R (R Z4796 u78 78) u90 90) u124 124)⟩,⟨⟨(R Z969 u91 91),(R Z5815 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2376,(R Z6933 u80 80),Z2376,Z2376⟩,Z3620,(R (R Z4937 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5307 u56 56) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1565,(R Z6170 u77 77),Z1565,Z1565⟩,⟨(R u53 Z2736 53),(R Z7182 u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4033 u56 56) u78 78)⟩,⟨⟨(R u4 Z347 4),(R (R Z5463 u91 91) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1928,(R (R Z6480 u46 46) u88 88),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z7386 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4522 u103 103)⟩,⟨⟨Z707,Z5673,Z707,Z707⟩,⟨(R u106 Z2184 106),(R (R Z6768 u77 77) u92 92),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3385,(R (R Z7641 u88 88) u92 92),Z3385,Z3385⟩,(R (R Z4818 u78 78) u93 93)⟩,⟨⟨Z1023,(R Z5840 u124 124),Z1023,Z1023⟩,⟨Z2450,(R (R Z6978 u46 46) u88 88),Z2450,Z2450⟩,Z3721,(R (R Z4976 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5359 u56 56) u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1734 u42 42),(R (R Z6258 u77 77) u95 95),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2761 53),Z7222,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4113 u126 126)⟩,⟨⟨(R u65 Z427 65),(R Z5502 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1974,Z6602,Z1974,Z1974⟩,⟨(R u57 Z3015 57),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4665 u126 126)⟩,⟨⟨(R (R (R Z755 u77 77) u80 80) u95 95),(R Z5718 u103 103),(R (R (R Z755 u77 77) u80 80) u95 95),(R (R (R Z755 u77 77) u80 80) u95 95)⟩,⟨Z2226,(R Z6791 u80 80),Z2226,Z2226⟩,⟨Z3467,(R Z7771 u95 95),Z3467,Z3467⟩,(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨⟨Z1134,(R (R Z5863 u56 56) u124 124),Z1134,Z1134⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3760,(R Z5032 u56 56)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5394 u90 90) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1818,(R Z6322 u80 80),Z1818,Z1818⟩,⟨(R u117 Z2843 117),(R Z7279 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4269 u90 90) u103 103)⟩,⟨⟨Z532,(R (R (R Z5538 u56 56) u93 93) u103 103),Z532,Z532⟩,⟨(R Z2056 u56 56),(R Z6674 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7463 u80 80),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,(R Z4739 u78 78)⟩,⟨⟨(R Z885 u22 22),(R (R Z5752 u103 103) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z2272 106),(R Z6897 u46 46),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3550,(R (R Z7843 u46 46) u47 47),Z3550,Z3550⟩,(R (R Z4890 u56 56) u78 78)⟩,⟨⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R Z5986 u92 92),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2634,(R Z7075 u80 80),Z2634,Z2634⟩,Z3837,(R (R Z5194 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5278,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1397,(R Z6110 u80 80),Z1397,Z1397⟩,⟨(R Z2714 u124 124),Z7146,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3883⟩,⟨⟨Z328,(R (R (R Z5428 u91 91) u93 93) u124 124),Z328,Z328⟩,⟨Z1865,Z6418,Z1865,Z1865⟩,⟨(R u121 Z2932 121),(R (R Z7338 u77 77) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4378 u93 93) u103 103)⟩,⟨⟨Z602,(R (R Z5577 u56 56) u93 93),Z602,Z602⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z7582 u92 92),Z3351,Z3351⟩,(R (R Z4801 u78 78) u91 91)⟩,⟨⟨(R u4 Z978 4),(R Z5820 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2428,(R Z6940 u80 80),Z2428,Z2428⟩,Z3642,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5312 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1569,(R Z6190 u92 92),Z1569,Z1569⟩,⟨(R u117 Z2740 117),(R Z7189 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u68 Z361 68),(R (R Z5479 u91 91) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1954,(R Z6502 u92 92),Z1954,Z1954⟩,⟨(R u57 Z2953 57),(R (R Z7399 u80 80) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4594⟩,⟨⟨Z713,(R Z5683 u56 56),Z713,Z713⟩,⟨(R u106 Z2188 106),(R (R Z6775 u46 46) u77 77),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3415,(R (R (R Z7656 u46 46) u88 88) u95 95),Z3415,Z3415⟩,(R (R (R Z4822 u56 56) u78 78) u93 93)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5845 u126 126),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2472,(R (R Z7005 u46 46) u95 95),Z2472,Z2472⟩,Z3729,Z4995⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5364 u90 90) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u106 Z1755 106),(R (R Z6278 u46 46) u77 77),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2785 117),(R Z7232 u88 88),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4193 u91 91)⟩,⟨⟨Z461,(R (R Z5507 u91 91) u124 124),Z461,Z461⟩,⟨(R Z1998 u47 47),(R Z6616 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R (R Z7430 u46 46) u80 80) u88 88),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R Z4682 u124 124)⟩,⟨⟨Z773,(R Z5724 u103 103),Z773,Z773⟩,⟨Z2236,(R Z6823 u88 88),Z2236,Z2236⟩,⟨Z3473,Z7798,Z3473,Z3473⟩,(R (R Z4872 u56 56) u78 78)⟩,⟨⟨Z1143,(R Z5868 u126 126),Z1143,Z1143⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7057 u77 77) u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3780,(R Z5040 u126 126)⟩⟩,⟨⟨⟨Z228,(R (R Z5399 u56 56) u90 90),Z228,Z228⟩,⟨(R u4 Z1828 4),(R (R Z6336 u46 46) u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u128 Z2893 128),(R (R (R Z7296 u77 77) u80 80) u92 92),(R u128 Z2893 128),(R u128 Z2893 128)⟩,(R Z4290 u90 90)⟩,⟨⟨(R Z544 u91 91),(R Z5554 u93 93),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z2071,(R Z6694 u46 46),Z2071,Z2071⟩,⟨Z3211,(R (R Z7470 u46 46) u80 80),Z3211,Z3211⟩,(R (R Z4749 u78 78) u126 126)⟩,⟨⟨(R u86 Z903 86),Z5796,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6905 u88 88),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3574,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨(R (R (R Z1282 u90 90) u91 91) u93 93),Z6010,(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2649,(R (R Z7079 u47 47) u80 80),Z2649,Z2649⟩,Z3859,(R (R Z5211 u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5221 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1342,(R Z6038 u77 77),Z1342,Z1342⟩,⟨Z2666,(R Z7091 u46 46),Z2666,Z2666⟩,Z3868⟩,⟨⟨(R u86 Z264 86),(R Z5407 u90 90),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u4 Z1837 4),(R Z6366 u95 95),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2914 57),(R (R (R Z7303 u46 46) u77 77) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u4 Z555 4),(R Z5561 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z2080 u103 103),Z6718,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u128 Z3243 128),(R (R Z7479 u46 46) u80 80),(R u128 Z3243 128),(R u128 Z3243 128)⟩,(R (R Z4780 u56 56) u78 78)⟩,⟨⟨Z940,Z5806,Z940,Z940⟩,⟨Z2332,(R (R Z6917 u77 77) u80 80),Z2332,Z2332⟩,Z3589,(R (R Z4902 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5294 u56 56),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1419 u32 32),Z6142,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u53 Z2725 53),(R Z7163 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z334,(R (R Z5452 u91 91) u126 126),Z334,Z334⟩,⟨(R u117 Z1903 117),(R (R Z6450 u88 88) u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2937 121),(R (R (R Z7366 u46 46) u77 77) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4418 u93 93)⟩,⟨⟨Z615,(R (R (R Z5582 u56 56) u93 93) u126 126),Z615,Z615⟩,⟨(R u106 Z2177 106),Z6746,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3359,(R (R Z7602 u47 47) u95 95),Z3359,Z3359⟩,(R (R (R Z4809 u56 56) u78 78) u91 91)⟩,⟨⟨(R u4 Z987 4),(R (R Z5832 u56 56) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2437,(R Z6960 u92 92),Z2437,Z2437⟩,Z3684,(R (R Z4963 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5335 u90 90) u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z1663 1),(R Z6218 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2747 117),(R Z7197 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4054⟩,⟨⟨(R u1 Z389 1),(R Z5489 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1965,(R (R Z6520 u46 46) u92 92),Z1965,Z1965⟩,⟨(R u57 Z3002 57),(R (R Z7411 u80 80) u88 88),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4612 u124 124)⟩,⟨⟨(R Z728 u47 47),(R Z5698 u56 56),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R Z2212 u47 47),(R (R Z6782 u80 80) u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3425,(R Z7671 u88 88),Z3425,Z3425⟩,(R (R Z4845 u56 56) u78 78)⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),(R (R Z5850 u124 124) u126 126),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2485,Z7017,Z2485,Z2485⟩,Z3737,(R (R Z5009 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5386 u56 56) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1788,(R Z6294 u80 80),Z1788,Z1788⟩,⟨(R u53 Z2818 53),(R Z7259 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4226⟩,⟨⟨Z493,(R (R Z5528 u56 56) u93 93),Z493,Z493⟩,⟨Z2032,(R Z6638 u46 46),Z2032,Z2032⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7440 u46 46) u80 80) u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4699 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5742 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2248,(R (R Z6852 u46 46) u95 95),Z2248,Z2248⟩,⟨Z3503,Z7806,Z3503,Z3503⟩,(R (R Z4880 u78 78) u124 124)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),Z5923,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2581,(R (R Z7065 u47 47) u77 77),Z2581,Z2581⟩,Z3791,(R (R Z5051 u56 56) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5232 u93 93) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1349,Z6070,Z1349,Z1349⟩,⟨Z2680,(R Z7111 u88 88),Z2680,Z2680⟩,Z3876⟩,⟨⟨Z301,(R (R (R Z5413 u56 56) u90 90) u126 126),Z301,Z301⟩,⟨(R u68 Z1853 68),Z6378,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2921 57),(R (R Z7323 u77 77) u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4354 u56 56) u91 91)⟩,⟨⟨(R u4 Z563 4),(R Z5567 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u57 Z2097 57),Z6731,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7510 u88 88),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩,(R (R (R Z4784 u78 78) u90 90) u91 91)⟩,⟨⟨Z966,(R (R Z5812 u56 56) u126 126),Z966,Z966⟩,⟨(R Z2346 u77 77),(R Z6927 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3595,Z4930⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5300 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1472 u30 30),(R Z6156 u46 46),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u53 Z2731 53),(R (R Z7176 u77 77) u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5460 u56 56) u91 91) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u117 Z1917 117),(R Z6469 u88 88),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2943 121),(R Z7381 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4498 u56 56)⟩,⟨⟨Z663,(R (R Z5586 u93 93) u126 126),Z663,Z663⟩,⟨(R u106 Z2181 106),(R Z6760 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3376,(R (R Z7635 u88 88) u92 92),Z3376,Z3376⟩,(R (R Z4814 u78 78) u93 93)⟩,⟨⟨(R u68 Z1006 68),(R Z5836 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2446,(R (R Z6973 u88 88) u95 95),Z2446,Z2446⟩,Z3692,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5352 u90 90) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u65 Z1698 65),(R (R Z6234 u77 77) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2752 117),(R Z7216 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4106 u56 56)⟩,⟨⟨(R u65 Z415 65),(R Z5493 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1971,(R Z6578 u95 95),Z1971,Z1971⟩,⟨(R u57 Z3012 57),(R (R Z7419 u46 46) u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4649⟩,⟨⟨(R (R (R Z752 u77 77) u80 80) u95 95),(R (R Z5705 u124 124) u126 126),(R (R (R Z752 u77 77) u80 80) u95 95),(R (R (R Z752 u77 77) u80 80) u95 95)⟩,⟨Z2221,(R Z6788 u80 80),Z2221,Z2221⟩,⟨Z3462,(R Z7707 u92 92),Z3462,Z3462⟩,(R (R Z4853 u78 78) u103 103)⟩,⟨⟨(R (R u86 Z1125 86) u88 88),(R (R Z5858 u56 56) u126 126),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u128 Z2494 128),(R Z7027 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3756,Z5023⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5390 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1815,(R (R Z6306 u80 80) u92 92),Z1815,Z1815⟩,⟨(R u53 Z2822 53),Z7265,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4250⟩,⟨⟨Z517,(R (R Z5533 u93 93) u103 103),Z517,Z517⟩,⟨Z2045,(R Z6658 u46 46),Z2045,Z2045⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7458 u47 47) u80 80) u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R Z4730 u126 126)⟩,⟨⟨(R u65 Z851 65),(R (R Z5749 u56 56) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2268 u42 42),(R Z6892 u95 95),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3546,(R Z7834 u47 47),Z3546,Z3546⟩,(R (R Z4885 u56 56) u78 78)⟩,⟨⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R Z5970 u80 80),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨Z2608,(R (R Z7070 u80 80) u88 88),Z2608,Z2608⟩,Z3823,(R Z5055 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5261 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1365,(R Z6086 u46 46),Z1365,Z1365⟩,⟨Z2704,(R (R Z7124 u46 46) u92 92),Z2704,Z2704⟩,Z3880⟩,⟨⟨Z306,(R (R Z5417 u90 90) u126 126),Z306,Z306⟩,⟨(R u68 Z1860 68),(R Z6402 u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2929 57),(R (R (R Z7334 u77 77) u88 88) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4366 u91 91)⟩,⟨⟨(R u68 Z581 68),(R Z5571 u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6736 u88 88),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3331,(R (R Z7574 u46 46) u88 88),Z3331,Z3331⟩,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨Z970,(R Z5816 u126 126),Z970,Z970⟩,⟨(R u106 Z2379 106),(R (R Z6934 u80 80) u88 88),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3633,(R (R Z4948 u56 56) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5308 u56 56) u126 126),Z88,Z88⟩,⟨Z1566,(R Z6174 u80 80),Z1566,Z1566⟩,⟨(R u117 Z2737 117),(R Z7183 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4035 u56 56) u78 78)⟩,⟨⟨(R u4 Z351 4),(R Z5474 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1937,(R (R Z6482 u47 47) u88 88),Z1937,Z1937⟩,⟨(R u57 Z2948 57),(R (R Z7388 u46 46) u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4526 u103 103)⟩,⟨⟨Z708,(R Z5676 u56 56),Z708,Z708⟩,⟨(R u106 Z2185 106),(R (R Z6770 u77 77) u95 95),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3390,(R (R Z7652 u88 88) u95 95),Z3390,Z3390⟩,(R (R Z4819 u78 78) u93 93)⟩,⟨⟨(R u53 Z1038 53),Z5842,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2451 u103 103),(R Z6985 u92 92),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3725,(R (R Z4977 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5360 u90 90) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1735,(R Z6262 u77 77),Z1735,Z1735⟩,⟨(R u117 Z2780 117),Z7225,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4118⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5503 u56 56) u91 91) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1975,Z6606,Z1975,Z1975⟩,⟨(R u121 Z3036 121),(R (R Z7427 u80 80) u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4671⟩,⟨⟨Z762,(R (R Z5721 u56 56) u103 103),Z762,Z762⟩,⟨Z2232,Z6798,Z2232,Z2232⟩,⟨Z3470,(R (R Z7779 u47 47) u95 95),Z3470,Z3470⟩,(R (R (R Z4857 u78 78) u103 103) u126 126)⟩,⟨⟨Z1135,(R (R Z5864 u56 56) u126 126),Z1135,Z1135⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7053 u77 77) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3762,Z5036⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5395 u90 90) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z1822 4),(R Z6326 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2845 117),(R Z7283 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4270 u90 90) u103 103)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5539 u93 93) u103 103) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z2067,(R Z6678 u47 47),Z2067,Z2067⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7466 u80 80),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,(R (R Z4740 u78 78) u103 103)⟩,⟨⟨(R Z887 u22 22),Z5789,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2293 u124 124),(R Z6901 u77 77),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3551,(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R u57 Z1239 57),Z5998,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2635,(R Z7076 u80 80),Z2635,Z2635⟩,Z3841,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1398,(R Z6122 u88 88),Z1398,Z1398⟩,⟨(R Z2716 u124 124),Z7152,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3884⟩,⟨⟨(R Z329 u103 103),(R (R (R Z5429 u91 91) u93 93) u126 126),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u121 Z2933 121),(R (R (R Z7339 u46 46) u77 77) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4390 u93 93)⟩,⟨⟨Z603,(R (R Z5578 u93 93) u124 124),Z603,Z603⟩,⟨(R u106 Z2166 106),Z6742,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3352,(R Z7583 u92 92),Z3352,Z3352⟩,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨(R u4 Z980 4),(R Z5821 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2430,(R Z6941 u80 80),Z2430,Z2430⟩,Z3651,(R (R Z4952 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5320 u90 90) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1570,(R Z6198 u95 95),Z1570,Z1570⟩,⟨(R u117 Z2741 117),(R (R Z7190 u80 80) u88 88),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u68 Z367 68),(R Z5480 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1957,(R Z6506 u92 92),Z1957,Z1957⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7400 u80 80) u92 92),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4600⟩,⟨⟨Z716,Z5687,Z716,Z716⟩,⟨Z2189,(R (R Z6776 u47 47) u77 77),Z2189,Z2189⟩,⟨Z3417,(R Z7660 u88 88),Z3417,Z3417⟩,(R (R (R Z4823 u78 78) u93 93) u124 124)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z5846,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7006 u47 47) u95 95),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3730,(R Z4998 u56 56)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5369 u56 56) u90 90) u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1761,(R (R Z6280 u46 46) u77 77),Z1761,Z1761⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7233 u88 88),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R Z4198 u93 93)⟩,⟨⟨(R Z462 u42 42),(R (R Z5508 u91 91) u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z2001 u47 47),(R Z6618 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3072,(R (R Z7432 u80 80) u88 88),Z3072,Z3072⟩,(R Z4683 u124 124)⟩,⟨⟨(R Z779 u32 32),(R Z5725 u103 103),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2238,(R Z6824 u88 88),Z2238,Z2238⟩,⟨Z3489,(R Z7799 u46 46),Z3489,Z3489⟩,(R (R Z4873 u78 78) u124 124)⟩,⟨⟨Z1146,(R (R (R Z5869 u56 56) u124 124) u126 126),Z1146,Z1146⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7059 u77 77) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3784,Z5041⟩⟩,⟨⟨⟨(R Z249 u22 22),(R (R Z5400 u90 90) u124 124),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u4 Z1831 4),(R (R Z6338 u47 47) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2896 128),(R (R (R Z7298 u77 77) u80 80) u95 95),(R u128 Z2896 128),(R u128 Z2896 128)⟩,(R (R Z4298 u56 56) u90 90)⟩,⟨⟨Z546,(R (R Z5555 u56 56) u93 93),Z546,Z546⟩,⟨Z2072,(R Z6696 u46 46),Z2072,Z2072⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7472 u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R Z4750 u78 78)⟩,⟨⟨(R Z914 u90 90),(R Z5798 u56 56),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2320 u46 46),(R Z6908 u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3575,(R (R (R Z4898 u56 56) u78 78) u124 124)⟩,⟨⟨Z1302,(R Z6014 u46 46),Z1302,Z1302⟩,⟨Z2658,(R Z7080 u80 80),Z2658,Z2658⟩,Z3860,(R Z5215 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18410 ok18410)
