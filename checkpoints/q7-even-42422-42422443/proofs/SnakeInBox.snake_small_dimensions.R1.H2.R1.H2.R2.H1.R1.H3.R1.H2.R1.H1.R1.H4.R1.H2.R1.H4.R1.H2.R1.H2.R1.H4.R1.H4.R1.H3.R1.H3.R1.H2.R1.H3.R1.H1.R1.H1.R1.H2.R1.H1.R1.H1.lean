import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32495 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227907) (lf 11006312484) (lf 90117)) (node (lf 127005875364007) (lf 138550948438074) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 8412634130898297126964) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1022435873809694758) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3309873) (lf 12751192124) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936861435992506508) (lf 1135026965347778618) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835899561) (lf 7969633027961332547596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3473755) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 12544308438262308438036) (lf 1135033564296691798) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7449731119) (lf 936826793993306126) (lf 7449731119) (lf 7449731119))) (node (node (lf 87971266199692) (lf 16912539653) (lf 87971266199692) (lf 87971266199692)) (node (lf 33539064487963) (lf 9371864818334892130348) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825607806998102042) (lf 1022401787740766228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523817079) (lf 108861718052886) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3260685) (lf 999890383050080294) (lf 1597579)) (node (lf 7046897705) (lf 1144026463994478599) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 8855419039062914973748) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 124807320944696) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 114362363281476) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 125356003328046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 8855401037858544992332) (lf 53331750412365) (lf 53331750412365)) (node (lf 909355) (lf 96766418878476) (lf 909355) (lf 909355))) (node (node (lf 12147957909) (lf 3424613) (lf 12147957909) (lf 12147957909)) (node (lf 93091568007182266614972436) (lf 123159932829786) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881943) (lf 9372063002007264231514) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 87970862596116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1843361) (lf 2064517) (lf 1843361) (lf 1843361)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1022408384944848918) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783927) (lf 118757591285786) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 319495) (lf 3293463) (lf 11811651632) (lf 319495)) (node (lf 11611234467) (lf 1144037459110920199) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 918834384776822838) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 124807723843652) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 79174434898054) (lf 3227975) (lf 999913472794525776) (lf 79174434898054)) (node (lf 8781505959233624260750) (lf 16912908340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 9150621000632472748108) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056395) (lf 114358605185036) (lf 2056395) (lf 2056395))) (node (node (lf 1677910037) (lf 3285391) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 16913301604) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 936830091722719252) (lf 811059) (lf 811059))) (node (node (lf 88253503491431971867082756) (lf 138550142418951) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819243169) (lf 9371765740242601426990) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621479638) (lf 16845586458) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905708437720) (lf 972865486348288032) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1187975) (lf 3162407) (lf 936853181466918968) (lf 1187975)) (node (lf 59927477755949) (lf 138554572333168) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535388872717) (lf 1135033562149208118) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 16846028880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456911) (lf 3424597) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849681) (lf 119859250413626) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698602707) (lf 1144034160575987790) (lf 14698602707) (lf 14698602707)) (node (lf 15906676941) (lf 7674566188674247294990) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 7527082324569524437036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930377) (lf 15234859020) (lf 136904298930377) (lf 136904298930377)) (node (lf 1728691) (lf 90170020102166) (lf 1728691) (lf 1728691))) (node (node (lf 8412526040113757855876) (lf 1116991672560844852) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 1135039059170557998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517664) (lf 15235022880) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105000128748) (lf 114359947362336) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 972867685371576356) (lf 548875)) (node (lf 8486322024707362447494) (lf 963882479503720524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023060679) (lf 9371864822732938641460) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 11140882470) (lf 1876069) (lf 1876069))) (node (node (lf 5033385995) (lf 3522869) (lf 14496235580) (lf 5033385995)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 9371972912422530613306) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9150666052579048063144) (lf 81373255860236) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403111059) (lf 3162463) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 15301640270) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1144052858179534934) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114718439) (lf 9530212366) (lf 17114718439) (lf 17114718439))) (node (node (lf 10738630796) (lf 12482723847) (lf 10738630796) (lf 10738630796)) (node (lf 94905178115550791936065562) (lf 1144008871808450604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331868826) (lf 1022413882368851988) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523800679) (lf 122055857782806) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 104464745218086) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1026938369496236039) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1135030263480057908) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 15234465848) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758472331) (lf 3522875) (lf 122058944790596) (lf 13758472331)) (node (lf 105015240155303) (lf 16912859182) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434513) (lf 8412697194487219961932) (lf 62127843434513) (lf 62127843434513)) (node (lf 109412288176133264657432618) (lf 9395699724) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777027746147745798) (lf 3359079) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99517749035156) (lf 136354072559706) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631495) (lf 8855473106447699329120) (lf 122609976631495) (lf 122609976631495)) (node (lf 132506789224625) (lf 7674584206371291693076) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 8855473077860397006892) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 972859989528608790) (lf 52232909938767) (lf 52232909938767)) (node (lf 2039929) (lf 738678303577374752) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1368199) (lf 3244315) (lf 114361021104176) (lf 1368199)) (node (lf 12550791339) (lf 1117018059967332357) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 981884780365332534) (lf 6107521091) (lf 6107521091)) (node (lf 9076870067985174806694) (lf 1022435875957178438) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140973581) (lf 3457357) (lf 999917870841036888) (lf 1140973581)) (node (lf 62125695688721) (lf 12214452278) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898653896) (lf 9372026965513663807564) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1941613) (lf 1044912086343974924) (lf 1941613) (lf 1941613))) (node (node (lf 2214797333) (lf 3457393) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 16913317990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 1022408384273760268) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056437) (lf 7969849205141493235732) (lf 2056437) (lf 2056437))) (node (node (lf 95119098552483) (lf 918833289090400308) (lf 95119098552483) (lf 95119098552483)) (node (lf 12752126112) (lf 1135019267960963118) (lf 12752126112) (lf 12752126112)) (node (lf 1843297) (lf 124805307629600) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 10737909792) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1187973) (lf 3375405) (lf 972886377069330488) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1144050653250650119) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 918836583800078394) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835916005) (lf 14496325720) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 3424599) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 131953878499386) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1144039658134208590) (lf 14698569875) (lf 14698569875)) (node (lf 15906480301) (lf 91268994875406) (lf 15906480301) (lf 15906480301))) (node (node (lf 1270064574753816586) (lf 3416479) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 31339772813337) (lf 9371756731943835041836) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117015867454570648) (lf 1022405085873045518) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 991349) (lf 82467399073814) (lf 991349) (lf 991349))) (node (node (lf 56628540203047) (lf 1008906381149601846) (lf 56628540203047) (lf 56628540203047)) (node (lf 6778626117) (lf 8486322028001467220020) (lf 6778626117) (lf 6778626117)) (node (lf 123710025113761) (lf 124805576097828) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093884496544902398014) (lf 999887084515459104) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 104464611000356) (lf 1138821)) (node (lf 3288670247) (lf 1026932874287022156) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 138550545334324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1022435874480783408) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3473719) (lf 107764890763326) (lf 13624254603)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271347279) (lf 9372062984415078187066) (lf 61029271347279) (lf 61029271347279)) (node (lf 9150666052578913616040) (lf 87970325725196) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161240211) (lf 3375457) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 2064462) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641372183) (lf 8855464095949909688410) (lf 52232641372183) (lf 52232641372183)) (node (lf 1974385) (lf 675621311724306452) (lf 1974385) (lf 1974385))) (node (node (lf 158336117121048) (lf 14630838362) (lf 158336117121048) (lf 158336117121048)) (node (lf 1126004372998078634) (lf 1135024765384966188) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321755) (lf 1022435872601735188) (lf 6510321755) (lf 6510321755)) (node (lf 7986798647) (lf 91269800181786) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 565253) (lf 3227925) (lf 114360350015526) (lf 565253)) (node (lf 1400875) (lf 138552827502678) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 9371972909123995729972) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 1859640) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13758734477) (lf 3277117) (lf 118760544075846) (lf 13758734477)) (node (lf 131404458762415) (lf 112162266251316) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553310987325458780586000) (lf 1135030265090670668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941707) (lf 9395732492) (lf 1941707) (lf 1941707))) (node (node (lf 118209782161559) (lf 3539303) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098977826827436180) (lf 126458870415456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068439) (lf 1135039062794436708) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919390896) (lf 91269397528596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11208532131) (lf 1080958476085460997) (lf 11208532131) (lf 11208532131)) (node (lf 12819292335) (lf 9372026947921477763116) (lf 12819292335) (lf 12819292335)) (node (lf 12913153249393756520526) (lf 1130525562327777302) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 13872496543863466164312) (lf 7231871362397781671968) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 335879) (lf 3244321) (lf 127555160834096) (lf 335879)) (node (lf 6862972516324592599178) (lf 1144039658738401380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 8412697182392592056374) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498697) (lf 1044959921408114758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 3490127) (lf 14898937948) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 126456051843126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898621072) (lf 1008923970718318670) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315693645) (lf 81373390077966) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972959257) (lf 3424627) (lf 5972959257) (lf 5972959257)) (node (lf 100617327796375) (lf 16913465464) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 1022421578413490188) (lf 8120901705) (lf 8120901705)) (node (lf 2056439) (lf 114359142055956) (lf 2056439) (lf 2056439))) (node (node (lf 99517413531813) (lf 1008905281637974068) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1135024765519183918) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1022431475360464928) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072827) (lf 8560172043696106668064) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253521) (lf 3359023) (lf 999917870841004088) (lf 1253521)) (node (lf 97318390292621) (lf 139654889267326) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9371864826031473524794) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 811100) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1204243) (lf 3211609) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 13690847308) (lf 3691421747) (lf 3691421747)) (node (lf 6241804357) (lf 139654889193550) (lf 6241804357) (lf 6241804357)) (node (lf 8523751535) (lf 9529917454) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698111115) (lf 3441023) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119897) (lf 8043618180232095678508) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 124804099670030) (lf 1794139) (lf 1794139)) (node (lf 958517) (lf 999881586957025302) (lf 958517) (lf 958517))) (node (node (lf 88859811120685952419553286) (lf 1144014369970962486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 918844288368394372) (lf 8043618184630142189620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709958062240) (lf 1044959919126413348) (lf 123709958062240) (lf 123709958062240)) (node (lf 140203773386943) (lf 91270471270436) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 127554355527716) (lf 1335431)) (node (lf 3825541157) (lf 1117004866834595916) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 8855401024664405458996) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 11811971120) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476885643) (lf 3227961) (lf 12751437886) (lf 11476885643)) (node (lf 61026049777679) (lf 11677581358) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 138552155947084) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892971) (lf 7969741114352389636108) (lf 892971) (lf 892971))) (node (node (lf 3556974613) (lf 3490145) (lf 3556974613) (lf 3556974613)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 1135033564565127258) (lf 122610110882003) (lf 122610110882003)) (node (lf 111225344864161882050265136) (lf 6051252713483388846100) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1319065) (lf 15436144742) (lf 1319065) (lf 1319065)) (node (lf 9224227823600260169882) (lf 9150566939844758159404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567305453124927564) (lf 15234924564) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 16712130775) (lf 999883785980313626) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1613957) (lf 3162391) (lf 11811618864) (lf 1613957)) (node (lf 3959808043) (lf 1026943869403299936) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 9372026952319524274228) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 1007676) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9961448974183116652550) (lf 3195205) (lf 127556637229126) (lf 9961448974183116652550)) (node (lf 131404458745999) (lf 125356405981236) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461164236816) (lf 9150611993433217990732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958091) (lf 107761535320076) (lf 1958091) (lf 1958091))) (node (node (lf 7896026202252887867526) (lf 3441003) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796951) (lf 139653010145376) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 1135039062928654438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 936830091722686484) (lf 958547) (lf 958547))) (node (node (lf 12013854883) (lf 1144008872412823596) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866551) (lf 8855247898978539700270) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862871) (lf 10067337238) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905775456473) (lf 7674638256163890004000) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598033) (lf 3195173) (lf 6174507064) (lf 598033)) (node (lf 33538124898317) (lf 138553901228134) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 8486529194683838267446) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 124808529150032) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436088337) (lf 3260753) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 139650191573046) (lf 11879702697) (lf 11879702697)) (node (lf 745555) (lf 1026940568519524430) (lf 745555) (lf 745555)) (node (lf 16980517101) (lf 82472901722126) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563877015) (lf 3252619) (lf 14563877015) (lf 14563877015)) (node (lf 135801968320663) (lf 1135002775152082988) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 124803965747212) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056403) (lf 720658407509721110) (lf 2056403) (lf 2056403))) (node (node (lf 6641602578041397330052) (lf 1035926879268028468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 9371927869829187059758) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 1022439171941974048) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105000128748) (lf 7969930276531855818784) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1646745) (lf 3522863) (lf 15570108472) (lf 1646745)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8412679170193105797178) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 16846143582) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812127763) (lf 3342681) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 125358016593996) (lf 3691405347) (lf 3691405347)) (node (lf 6241689621) (lf 1135030265761759318) (lf 6241689621) (lf 6241689621)) (node (lf 7449927759) (lf 107761669537806) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805797005) (lf 98965106622469) (lf 10805797005) (lf 10805797005)) (node (lf 11511308765289616048152) (lf 7896125292435443646508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357961290) (lf 1044959917650018318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549861) (lf 7674701301061115166742) (lf 16980549861) (lf 16980549861))) (node (node (lf 127005875314855) (lf 1080966172666970119) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649892996) (lf 918833285265195060) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 1022413883576811558) (lf 827491) (lf 827491)) (node (lf 1148555359906676926) (lf 936838887815708708) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 855774093315112996) (lf 155653)) (node (lf 6715398561535624495238) (lf 138550947823623) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98530627489893313900199942) (lf 8855355988668131672116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 124805710577702) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3375413) (lf 13153894460) (lf 1812045835)) (node (lf 1062946280693907596) (lf 123156845821996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 9371927876426256826426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803273) (lf 639588119074684940) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 14362001486) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262711091220) (lf 9150666042126304673878) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16175194343) (lf 114358739402766) (lf 16175194343) (lf 16175194343))) (node (node (lf 10738679956) (lf 11678048302) (lf 10738679956) (lf 10738679956)) (node (lf 94905178124558541550665770) (lf 963864884029276204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 1022405086275698708) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147495) (lf 114359276273686) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3293453) (lf 11140562982) (lf 1335443)) (node (lf 11342766245) (lf 16912523342) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1135026964945125428) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 124807723647032) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887797105876965343236) (lf 3440955) (lf 118760409858116) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 126455514972206) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 9150548943038434689100) (lf 62127843434573) (lf 62127843434573)) (node (lf 811083) (lf 882782497342423052) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 3457381) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 125358956118106) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 1144052858447970394) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 738671706776043540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15100813465) (lf 2064391) (lf 15100813465) (lf 15100813465)) (node (lf 34638576148527) (lf 8855464070661142249516) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 124804636540950) (lf 53332690001999) (lf 53332690001999)) (node (lf 16577781975) (lf 10335518746) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 581639) (lf 3326231) (lf 104465416306736) (lf 581639)) (node (lf 12550774955) (lf 1035953267547095140) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 8412634131997808754742) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 15235317828) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 783705509597364358) (lf 3260743) (lf 13959397456) (lf 783705509597364358)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1135033563625603148) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 8560262104693537964044) (lf 2056363) (lf 2056363))) (node (node (lf 2214797335) (lf 3375473) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 1022399588180606988) (lf 6510288983) (lf 6510288983)) (node (lf 679987) (lf 81370034962452) (lf 679987) (lf 679987))) (node (node (lf 88255274378863047984037892) (lf 138550143148078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12752126112) (lf 837765193437495342) (lf 12752126112) (lf 12752126112)) (node (lf 139653010940122) (lf 1022407286104293408) (lf 139653010940122) (lf 139653010940122)) (node (lf 1121531563521933528) (lf 87967104696352) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1253511) (lf 3227943) (lf 972881979022753848) (lf 1253511)) (node (lf 59926672416781) (lf 1144046255673950320) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132727140365) (lf 1135039059707428918) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807456308923179341512744) (lf 124809066020952) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940559) (lf 3473749) (lf 14026940559) (lf 14026940559)) (node (lf 11879686313) (lf 123157785346106) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 138553498271822) (lf 14430134467) (lf 14430134467)) (node (lf 15906676909) (lf 7969714093854136991758) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974220062870) (lf 8855247897879028072492) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930329) (lf 16845471756) (lf 136904298930329) (lf 136904298930329)) (node (lf 9224480056518695862450) (lf 7674593214670058078230) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1368103) (lf 1116991671687872519) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1144052855495180334) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 16845635616) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 2089087) (lf 972865486616985632) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 90166127984676) (lf 286739)) (node (lf 8486322024707295297670) (lf 1026932871938015237) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 981883680853704756) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 15235072038) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9597722763) (lf 3359031) (lf 753724) (lf 9597722763)) (node (lf 34637904994347) (lf 136350985551916) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523139599) (lf 1135039059975864378) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855486620552901755048) (lf 7969669056758351577100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 3244383) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 15435874382) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 8855446081551400173658) (lf 65427317923927) (lf 65427317923927)) (node (lf 16040911023) (lf 122055320911886) (lf 16040911023) (lf 16040911023))) (node (node (lf 1318945) (lf 12483354682) (lf 1318945) (lf 1318945)) (node (lf 94905178124557991190806554) (lf 8043744281021662281772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331803290) (lf 124804502323220) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8523800663) (lf 127553416003606) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 106501) (lf 3260687) (lf 107763280150566) (lf 106501)) (node (lf 15637749925) (lf 1026938371845161046) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 8486529193584326639668) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 138003608223800) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3178813) (lf 936857580318883910) (lf 112711552835723)) (node (lf 97318524477583) (lf 139649654702126) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 8855419052257054507084) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958125) (lf 855760899175579660) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546404981246148614) (lf 3408231) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134152566751396) (lf 16913219674) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976631447) (lf 1135033564967780448) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 7969732111551181389844) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2885984291) (lf 810742499852582956) (lf 2885984291) (lf 2885984291)) (node (lf 12819325111) (lf 1135033561478119468) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 1022435872735952918) (lf 69825364451415) (lf 69825364451415)) (node (lf 66528440295513) (lf 738678303845810208) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1630343) (lf 3277083) (lf 118759067680816) (lf 1630343)) (node (lf 11745452171) (lf 1117018059967332359) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 1080963973643878454) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 124807858061382) (lf 1908841) (lf 1908841))) (node (node (lf 2214731791) (lf 3490125) (lf 14496268376) (lf 2214731791)) (node (lf 62125695672361) (lf 119858981978166) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229187940496) (lf 9372062994310682837068) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584194661) (lf 9395994636) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410069) (lf 3482023) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 136355548954736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882073) (lf 1022413881831981068) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007267) (lf 104463537258516) (lf 2007267) (lf 2007267))) (node (node (lf 99517413499043) (lf 98965106835508) (lf 99517413499043) (lf 99517413499043)) (node (lf 12752126112) (lf 1035923578652573742) (lf 12752126112) (lf 12752126112)) (node (lf 53332690051161) (lf 124805307662368) (lf 53332690051161) (lf 53332690051161)) (node (lf 1040507) (lf 7305793446681575456800) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1253509) (lf 3440941) (lf 999907975236206648) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 1144050653854679160) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 8043699252721969889338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608659657) (lf 15235481688) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879587985) (lf 3473751) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 136351925076026) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 138553900974158) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298240007367613317292) (lf 792711603769704462) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12550627475) (lf 3359103) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136309) (lf 7527091331768779194412) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117012018962432152) (lf 1022407284896333838) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131061) (lf 891795194289520662) (lf 8121131061) (lf 8121131061))) (node (node (lf 88858040197222780681601030) (lf 1035927978779656246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1135007173735530548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 1022425978070679588) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544365527102) (lf 10738171936) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 114360215797796) (lf 1204357)) (node (lf 3825541159) (lf 1035940073541779532) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575462789254) (lf 1144013269854961716) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 107598678076771388835266596) (lf 124806381666352) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3522871) (lf 108864402407486) (lf 10403045515)) (node (lf 34637904994319) (lf 100067235512366) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 1144052856300486714) (lf 52232238784527) (lf 52232238784527)) (node (lf 909421) (lf 7969732107153134878732) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 17046683726) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 9150612001129799385178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 675621311992741908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 158336117121040) (lf 15033491552) (lf 158336117121040) (lf 158336117121040)) (node (lf 1126004372998078618) (lf 9371909854331165917228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555817037) (lf 124804502618132) (lf 53332555817037) (lf 53332555817037)) (node (lf 7986667575) (lf 96767358402586) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1155205) (lf 3277077) (lf 118758396592166) (lf 1155205)) (node (lf 3154485291) (lf 1117012562409111557) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 8855473082258443518004) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 2056248) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 999907975236386886) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 117659824472116) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901283135817486237712) (lf 9371954907919625748556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941675) (lf 104463000387596) (lf 1941675) (lf 1941675))) (node (node (lf 118209782145171) (lf 3228009) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566636692) (lf 131956428636256) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804116066455) (lf 9372026978707803340900) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367650955440) (lf 96766955749396) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11476967587) (lf 1080958476085460999) (lf 11476967587) (lf 11476967587)) (node (lf 17114325175) (lf 9372062976718496792620) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357932668993614) (lf 1044959918186889238) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 13872496543863466164280) (lf 7969741125347505913888) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598023) (lf 3277089) (lf 104457765879864) (lf 598023)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 8855419040162426601526) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642343) (lf 13288366150) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 3178833) (lf 15570108508) (lf 3288473613)) (node (lf 11879702701) (lf 131953610063926) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609772716176) (lf 138552827101262) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693613) (lf 5903633721598635327502) (lf 7315693613) (lf 7315693613))) (node (node (lf 5973155865) (lf 3473779) (lf 5973155865) (lf 5973155865)) (node (lf 105015642742935) (lf 139654620758136) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 1022425976460066828) (lf 8120901657) (lf 8120901657)) (node (lf 2023651) (lf 9932865556) (lf 2023651) (lf 2023651))) (node (node (lf 125905692598437) (lf 1026919677798285317) (lf 125905692598437) (lf 125905692598437)) (node (lf 97322144410151951708749891) (lf 8855419035764380090414) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 1022435873407041568) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089211) (lf 107762877497376) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384593) (lf 3408175) (lf 14496235576) (lf 1384593)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 981886979388588090) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 1859676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1543675923) (lf 3227993) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 117661435084876) (lf 3959857203) (lf 3959857203)) (node (lf 6241853509) (lf 8265123247394833252438) (lf 6241853509) (lf 6241853509)) (node (lf 7584211023) (lf 999877188910546958) (lf 7584211023) (lf 7584211023))) (node (node (lf 14698373275) (lf 3473791) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 9150422824656682041388) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52233044189211) (lf 1022425976594284558) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980582645) (lf 10066788374) (lf 16980582645) (lf 16980582645))) (node (node (lf 100616656707747) (lf 1026922978548154426) (lf 100616656707747) (lf 100616656707747)) (node (lf 8412634141899923931268) (lf 8264979113515059462196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709957996704) (lf 11006664740) (lf 123709957996704) (lf 123709957996704)) (node (lf 1148555360443678942) (lf 7969786163542802956324) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 96768163708966) (lf 1597575)) (node (lf 7046766629) (lf 138552156397644) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 1135024765921837108) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 11812167728) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624369291) (lf 3277113) (lf 127556100358206) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 117659421818926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 1144026463994495052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909411) (lf 91268860657676) (lf 909411) (lf 909411))) (node (node (lf 10182836929063844724740) (lf 3514795) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 136353804124246) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 9371981937213971415130) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510795824) (lf 720657307998093332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15100813465) (lf 16107233392) (lf 15100813465) (lf 15100813465)) (node (lf 33539064504365) (lf 1135026964408254508) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 16845537300) (lf 1826911) (lf 1826911)) (node (lf 16712130743) (lf 10335256602) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1105927) (lf 3211543) (lf 972874282441343024) (lf 1105927)) (node (lf 3959775267) (lf 1035951068658057312) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 1144052855897833524) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 2056252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593089371192508422) (lf 3227973) (lf 972891874896052304) (lf 9961593089371192508422)) (node (lf 8781505959783715651750) (lf 126455917625396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 1135032464113958988) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958059) (lf 7969885229540465754124) (lf 1958059) (lf 1958059))) (node (node (lf 963870386017198214) (lf 3457387) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638441930791) (lf 126459138850916) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1135043460975231078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974947) (lf 81370034929684) (lf 974947) (lf 974947))) (node (node (lf 8338730055520019054755) (lf 810743599364210734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 1135006073821233198) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612375) (lf 16845553686) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641238745) (lf 96767761055776) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 598041) (lf 3227941) (lf 122052099407928) (lf 598041)) (node (lf 33538393350181) (lf 138553901244518) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 9150611981338590085174) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 1044959922079203408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219409) (lf 3342673) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 112162668904506) (lf 132503030849705) (lf 132503030849705)) (node (lf 680003) (lf 1080983764853276750) (lf 680003) (lf 680003)) (node (lf 16175177933) (lf 84671925010446) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805780629) (lf 3375481) (lf 10805780629) (lf 10805780629)) (node (lf 855784546461073558) (lf 9371729710346070769708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509721) (lf 1022439170599796748) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056371) (lf 7231844335302459260950) (lf 2056371) (lf 2056371))) (node (node (lf 8412490009117514285188) (lf 1035926879402246196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 1135030263077404718) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 1130525562998865952) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105000128748) (lf 936836689597956128) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1646761) (lf 3211569) (lf 882809985133166652) (lf 1646761)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 9150548933142830039098) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 15571116136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422740499) (lf 3359067) (lf 3422740499) (lf 3422740499)) (node (lf 3959840787) (lf 131955086458956) (lf 3959840787) (lf 3959840787)) (node (lf 12544308438262711205956) (lf 9371954913417183887446) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7449927727) (lf 891790797719519246) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094669) (lf 100064618266629) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 8043699245025388494892) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 15234875406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549813) (lf 7969849206241004863510) (lf 16980549813) (lf 16980549813))) (node (node (lf 100617059360931) (lf 1116994970222804997) (lf 100617059360931) (lf 100617059360931)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 124805710282790) (lf 843875) (lf 843875)) (node (lf 9408965512754617893054) (lf 972867685371543588) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155659) (lf 3293443) (lf 882795691481989156) (lf 155659)) (node (lf 8486285992611741450374) (lf 138550948454458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 9150503893848021368884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1130525563401519142) (lf 1859779) (lf 1859779))) (node (node (lf 1812062219) (lf 3424565) (lf 13288128572) (lf 1812062219)) (node (lf 1062944631225090188) (lf 125355869110316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027697804) (lf 1135030263882711098) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905372803241) (lf 78074720927756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 14630469710) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1135039061854912598) (lf 1761367) (lf 1761367)) (node (lf 17114734831) (lf 118756785979406) (lf 17114734831) (lf 17114734831))) (node (node (lf 10738679948) (lf 12214919222) (lf 10738679948) (lf 10738679948)) (node (lf 94905178124558541550665754) (lf 981879282807193644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 1022407285298987028) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147479) (lf 118757322850326) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3162383) (lf 7674701309857208188966) (lf 1597587)) (node (lf 11879653543) (lf 16912072711) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 9371927873127721943092) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 124807857881144) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 999906875724759108) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 131953073193006) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 1135024767532449868) (lf 62128917192783) (lf 62128917192783)) (node (lf 811051) (lf 972854491232010252) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 3506533) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 126458467762266) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 8486529217773582450784) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 7010501419716539875348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100813457) (lf 2064519) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 1135032461966475308) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1022425977131155478) (lf 69825498701911) (lf 69825498701911)) (node (lf 16577781943) (lf 122056126218266) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1171591) (lf 3162395) (lf 107763951239216) (lf 1171591)) (node (lf 11611234443) (lf 1035953267681312868) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 8855355989767643299894) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 16845930564) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95667176464518) (lf 3342663) (lf 122059750096976) (lf 95667176464518)) (node (lf 62125695688749) (lf 102266795671606) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 9371981929517390020684) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 118756651761676) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 3408241) (lf 3825410071) (lf 3825410071)) (node (lf 65425170161703) (lf 131956831289446) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 1022401787203895308) (lf 8120901719) (lf 8120901719)) (node (lf 111830139851395718072385586) (lf 999880487445430292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414891845003001860) (lf 819754097153851444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1556656) (lf 1135009372356165678) (lf 1556656) (lf 1556656)) (node (lf 139653010940118) (lf 1022408385615937568) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905708339416) (lf 1044923081459957792) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1384583) (lf 3260711) (lf 12751192120) (lf 1384583)) (node (lf 33538124849165) (lf 1144046255808168048) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 1135043457754005558) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751456828358694338600) (lf 1022439175700070488) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805715085) (lf 3490133) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 125356808634426) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1144037459110920270) (lf 14430134419) (lf 14430134419)) (node (lf 16980484301) (lf 87970459942926) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707979) (lf 3187075) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653868811560468630) (lf 9150395803058917769260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 1022398488803180558) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007157) (lf 91269531746326) (lf 2007157) (lf 2007157))) (node (node (lf 30239724216359) (lf 1144013270459334708) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530505150531) (lf 7527091336166825705524) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179345) (lf 1022408385884373028) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544902529118) (lf 8191327234213792120864) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 999889283538452516) (lf 548899)) (node (lf 1384489) (lf 1026932874152804428) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 1008905279020580916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 64328745918533) (lf 11141079078) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10403029131) (lf 3408183) (lf 14898937916) (lf 10403029131)) (node (lf 26941189349391) (lf 16912842796) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784583) (lf 9372026955618059157562) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150634525732254580904) (lf 82472767504396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161207443) (lf 3277151) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 16107044942) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1135030266030194778) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718383) (lf 127552879132686) (lf 17114718383) (lf 17114718383))) (node (node (lf 158331889188880) (lf 13691314252) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911276699) (lf 8412679162496524402732) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020317460381850) (lf 124804502355988) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523800631) (lf 87971265249306) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 172037) (lf 3178773) (lf 108862791794726) (lf 172037)) (node (lf 15637815465) (lf 1035945571099918422) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 8855464075059188760628) (lf 13490512069) (lf 13490512069)) (node (lf 65427989127207) (lf 127558583386168) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11611021453) (lf 3195197) (lf 8560226107782356140102) (lf 11611021453)) (node (lf 131403519221927) (lf 100067638165556) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192777) (lf 9150566957436944203852) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941731) (lf 972854491232043020) (lf 1941731) (lf 1941731))) (node (node (lf 10256777044238889312262) (lf 3424615) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134152566751380) (lf 139652607492186) (lf 134152566751380) (lf 134152566751380)) (node (lf 118211661586583) (lf 1144052858850623584) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 738671708923527188) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422855203) (lf 918828890909671468) (lf 3422855203) (lf 3422855203)) (node (lf 12819325103) (lf 9371981911925203976236) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451407) (lf 124804636835862) (lf 69825364451407) (lf 69825364451407)) (node (lf 66528440295481) (lf 90170691190816) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 139271) (lf 3178785) (lf 11811913776) (lf 139271)) (node (lf 12550758563) (lf 138553766739973) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 138550679552054) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 1022439174492110918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473615) (lf 3440975) (lf 122060286967896) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 123157516910646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080978823225868432) (lf 1144052857508446284) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584194637) (lf 122055186694156) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 3359091) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841255) (lf 16913399920) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 124803965452300) (lf 6510288969) (lf 6510288969)) (node (lf 2007251) (lf 107762072190996) (lf 2007251) (lf 2007251))) (node (node (lf 125905692565667) (lf 963869285364187188) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441952) (lf 1116988373153202222) (lf 1441952) (lf 1441952)) (node (lf 53332690051153) (lf 1022424878290599968) (lf 53332690051153) (lf 53332690051153)) (node (lf 1007707) (lf 7674728328156437577760) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384581) (lf 3457325) (lf 13288128568) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 139654889250942) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 8412634134196832010298) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608659625) (lf 124809468690524) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14027071633) (lf 3490135) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 16912957498) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973368901) (lf 138554572144718) (lf 5973368901) (lf 5973368901)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 3383707) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136297) (lf 1135007173198659628) (lf 66524279136297) (lf 66524279136297)) (node (lf 9150593986187843141784) (lf 1022408384407977998) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 958565) (lf 936831191234314262) (lf 958565) (lf 958565))) (node (node (lf 88859811084653856798556166) (lf 1035927978913873974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 7527109350565335220276) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958062288) (lf 1022435873675477028) (lf 123709958062288) (lf 123709958062288)) (node (lf 115457101795695841518534718) (lf 122056528871456) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 118758262374436) (lf 1138823)) (node (lf 7046766631) (lf 1117004865827602437) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 8043744285419708792884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307766132933) (lf 1130525564072607792) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476787339) (lf 3178809) (lf 114361960628286) (lf 11476787339)) (node (lf 25841409253391) (lf 102266258800686) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 1026932871938031692) (lf 43435743043599) (lf 43435743043599)) (node (lf 893027) (lf 90169349013516) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 119861129461846) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 9371972930014716657754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992464) (lf 82473304375316) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1297089471455625232) (lf 15301927012) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1126004372998013082) (lf 8412697176895033917484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869901) (lf 1130525562193559572) (lf 6241869901) (lf 6241869901)) (node (lf 17114800375) (lf 10335223834) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1220741) (lf 3293461) (lf 122056931524646) (lf 1220741)) (node (lf 3020251171) (lf 138553095921754) (lf 3020251171) (lf 3020251171)) (node (lf 14027399365) (lf 1135033562014990388) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 15234465852) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1171471) (lf 3547567) (lf 13288308806) (lf 1171471)) (node (lf 105015105904783) (lf 119858847760436) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298487312) (lf 8486529206778466173004) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1958115) (lf 7969876222341210996748) (lf 1958115) (lf 1958115))) (node (node (lf 819738705199775878) (lf 3359083) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1135043460841013348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085497268139327664) (lf 81367887446036) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013838499) (lf 1116987273641295877) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 1144052855360962604) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 10067140630) (lf 123710025195735) (lf 123710025195735)) (node (lf 13872496543863466033208) (lf 8560036935707285307424) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 204817) (lf 3326241) (lf 108856349261880) (lf 204817)) (node (lf 26941055131685) (lf 1117019160485757030) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 9371927874227233570870) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642341) (lf 15235334214) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 3211601) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 136351656640566) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1144031961552699470) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 6124994650483552600078) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893333) (lf 3506547) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322663) (lf 17047715966) (lf 135802505322663) (lf 135802505322663)) (node (lf 103972048137830297584074776) (lf 1022431474018287628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023635) (lf 127553281785876) (lf 2023635) (lf 2023635))) (node (node (lf 125906229469349) (lf 1026919680013271092) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 9150566940944269787182) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 87967574753312) (lf 53332689952801) (lf 53332689952801)) (node (lf 2056411) (lf 8560181050895361425440) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646737) (lf 3440943) (lf 753720) (lf 1646737)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1080966172667134010) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 2056284) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812111379) (lf 3277145) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 119860458373196) (lf 3557187619) (lf 3557187619)) (node (lf 6241853461) (lf 1135026967226826838) (lf 6241853461) (lf 6241853461)) (node (lf 7584210991) (lf 9529950222) (lf 7584210991) (lf 7584210991))) (node (node (lf 981886983751221386) (lf 3506559) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94300641405253634983526424) (lf 1135009372221947948) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51133398278171) (lf 1022435872199081998) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114405) (lf 82469546590230) (lf 16712114405) (lf 16712114405))) (node (node (lf 100617059377319) (lf 1026922978682372154) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026930679425286276) (lf 8412553066105004310580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976446263456) (lf 15235055652) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678910) (lf 96768029491236) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 936839987327336486) (lf 1204363)) (node (lf 3825606697) (lf 138552156414028) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 9371909858729212428340) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 16845766704) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 7674737355146901635140) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 119858445107246) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 8412679180088710447180) (lf 1712209) (lf 1712209)) (node (lf 1007727) (lf 792710504258076684) (lf 1007727) (lf 1007727))) (node (node (lf 10268876947) (lf 3375461) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337380) (lf 16913186902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 1135039062123348058) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074449) (lf 720657308266528788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1319057) (lf 16644104312) (lf 1319057) (lf 1319057)) (node (lf 1423171021246464044) (lf 9371927868729675431980) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690034775) (lf 1022405086409916438) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783975) (lf 104463939911706) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 122887) (lf 3227927) (lf 96763197751344) (lf 122887)) (node (lf 3959775243) (lf 138553498271749) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 8855274924974350483510) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 16845881406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723237347941498886) (lf 3342661) (lf 8191327260602071187536) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 131953475846196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579145) (lf 9371972922318135263308) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859787) (lf 8560181039900245147660) (lf 1859787) (lf 1859787))) (node (node (lf 963870385950048390) (lf 3506539) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638441930775) (lf 131956697071716) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 1135043461646319728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974931) (lf 9932570644) (lf 974931) (lf 974931))) (node (node (lf 1351717) (lf 1116988374160179246) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 819750794927980590) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479638) (lf 1022425977399590938) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521933528) (lf 87964957212704) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 598057) (lf 3260709) (lf 127550328635448) (lf 598057)) (node (lf 26941055082509) (lf 138554572316784) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688525) (lf 9371972910223507357750) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500738601) (lf 13959454800) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731956877) (lf 3375445) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 12482887738) (lf 11879702673) (lf 11879702673)) (node (lf 679955) (lf 1117012562409111630) (lf 679955) (lf 679955)) (node (lf 16175177901) (lf 6125039686479826386958) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877013) (lf 3408249) (lf 14563877013) (lf 14563877013)) (node (lf 1107989974220161190) (lf 6715425585324827770924) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043081) (lf 1130525561656688652) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859795) (lf 7969714098252183502870) (lf 1859795) (lf 1859795))) (node (node (lf 8412526037914533249156) (lf 1080962875541815348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 1135032462100693038) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1044959918857977888) (lf 53332287299617) (lf 53332287299617)) (node (lf 16980590836) (lf 8191291205416773091360) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 7379454317793767374980) (lf 3244337) (lf 936853181466918972) (lf 7379454317793767374980)) (node (lf 792728653582860428) (lf 11543363628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 8412697184591615311930) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 639588116927201292) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5570224147) (lf 3391835) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 136353133035596) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262711205908) (lf 1135032464785047638) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8523735119) (lf 8560181040999756775438) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805747853) (lf 136348502523909) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399027) (lf 8855355984270085161004) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825608357357895706) (lf 16845488142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547829) (lf 104463671476246) (lf 16443547829) (lf 16443547829))) (node (node (lf 127005338427555) (lf 1116994971095728186) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834058006599) (lf 8043699249423435006004) (lf 47834058006599) (lf 47834058006599)) (node (lf 811075) (lf 1022424878693253158) (lf 811075) (lf 811075)) (node (lf 3162371) (lf 90166127951908) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286731) (lf 3416479) (lf 936838887815741476) (lf 286731)) (node (lf 8486322021408760414342) (lf 112159246368844) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 1135019268363616308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747))) (node (node (lf 2885902347) (lf 3473717) (lf 13959299132) (lf 2885902347)) (node (lf 1062946280693858444) (lf 126455380754476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062962225558880396) (lf 8855464078357723643962) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9150666052579048063176) (lf 666609714691473420) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 3195229) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 15033172046) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587159) (lf 9372026971011221946454) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175194287) (lf 999877188910809102) (lf 16175194287) (lf 16175194287))) (node (node (lf 10335977612) (lf 12482723845) (lf 10335977612) (lf 10335977612)) (node (lf 94905178124558541550600218) (lf 138550008463404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868874) (lf 1022408384810631188) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8121147447) (lf 10067083286) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3211535) (lf 7969849215037097885734) (lf 1597603)) (node (lf 15637749927) (lf 16912539726) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 8855446060660679245876) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 6644531256) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797121270329483268) (lf 3506491) (lf 13154091076) (lf 9887797121270329483268)) (node (lf 97318524510351) (lf 136351119769646) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412305) (lf 9371909871923351961676) (lf 53331750412305) (lf 53331750412305)) (node (lf 614443) (lf 76971988418572) (lf 614443) (lf 614443))) (node (node (lf 10256632912558071889926) (lf 3539301) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702322458773) (lf 131956025983066) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 8855464099248444571744) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057660081) (lf 7231862348601457147924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 9371972904725949218860) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 1022431474689376278) (lf 69825498701903) (lf 69825498701903)) (node (lf 16577650871) (lf 127553684439066) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1237127) (lf 3195163) (lf 108863462883376) (lf 1237127)) (node (lf 11745452195) (lf 1080989263955099748) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 9371864823832450269238) (lf 6107553867) (lf 6107553867)) (node (lf 9076843046387410583718) (lf 1022431477910601798) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 3375437) (lf 127557308317776) (lf 1187857)) (node (lf 62125695688745) (lf 112162400469046) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 1135039061183823948) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 999876089399181324) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893719) (lf 3441009) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 136354877866086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1022407284762116108) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023669) (lf 9932603412) (lf 2023669) (lf 2023669))) (node (node (lf 88255274414894044227608580) (lf 918833288956182580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1556640) (lf 8043699246124900122670) (lf 1556640) (lf 1556640)) (node (lf 139652943790294) (lf 1022413883174158368) (lf 139652943790294) (lf 139652943790294)) (node (lf 136905574121688) (lf 10737877024) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1646727) (lf 3309863) (lf 13153894456) (lf 1646727)) (node (lf 59927477723149) (lf 138555109204088) (lf 59927477723149) (lf 59927477723149)) (node (lf 59929625468941) (lf 1144052856032051254) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789404901) (lf 1044959922616074328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 3408215) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 126456320278586) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 138553766740046) (lf 14698569923) (lf 14698569923)) (node (lf 16980484269) (lf 90169483231246) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270046982567772170) (lf 3219847) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 31339772813353) (lf 1135006073687015468) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 1022399588314824718) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131109) (lf 96767089967126) (lf 8121131109) (lf 8121131109))) (node (node (lf 56628540153895) (lf 100064618463286) (lf 56628540153895) (lf 56628540153895)) (node (lf 6778560579) (lf 8043600170231632674868) (lf 6778560579) (lf 6778560579)) (node (lf 123710025179297) (lf 124805576065060) (lf 123710025179297) (lf 123710025179297)) (node (lf 14093884496544902529086) (lf 118757993938976) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 11006345252) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1026932871938015239) (lf 2751782949) (lf 2751782949)) (node (lf 1035937878814244998) (lf 1080962874132250676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076773038304280644) (lf 16845684774) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3424567) (lf 15570108476) (lf 11476770955)) (node (lf 34637904994343) (lf 139649520484396) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1135043458022441018) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579047833768) (lf 84671790792716) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 16643981390) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 9371954915616207143002) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788341934) (lf 5903633724897170210836) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1297089471455625232) (lf 1105998) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911211163) (lf 8855401020266358947884) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1022425976996937748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798679) (lf 90170288537626) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 303109) (lf 3195157) (lf 7969930279830390702118) (lf 303109)) (node (lf 1044931881915957412) (lf 1080981567373705302) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027399367) (lf 1135032462503346228) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 811064) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758505101) (lf 3244349) (lf 114362497499206) (lf 13758505101)) (node (lf 105015240155279) (lf 102266661453876) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461298487368) (lf 1135026966555738188) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2056429) (lf 76971988451340) (lf 2056429) (lf 2056429))) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 125359358771296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976533143) (lf 1135033565236215908) (lf 122609976533143) (lf 122609976533143)) (node (lf 8892402629997261095088) (lf 90169885884436) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 87650737709102135901454371) (lf 1026915279751708677) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325179) (lf 1135039059036340268) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 1022439171270885398) (lf 69825364418639) (lf 69825364418639)) (node (lf 66527500640313) (lf 747685502832132128) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204807) (lf 3211553) (lf 122057602613296) (lf 204807)) (node (lf 12550758539) (lf 138553767026788) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 9150548930943806783542) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 1130525565549002822) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957263) (lf 3457359) (lf 127557845188696) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 125356540198966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653840) (lf 981902372551442510) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584194605) (lf 127552744914956) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 3391859) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841239) (lf 139654083887216) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 124803965485068) (lf 8120967257) (lf 8120967257)) (node (lf 2007219) (lf 108861583835156) (lf 2007219) (lf 2007219))) (node (node (lf 125906229436579) (lf 1008905281503756340) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 138550142681134) (lf 1597507) (lf 1597507)) (node (lf 53332690051105) (lf 1022425977802244128) (lf 53332690051105) (lf 53332690051105)) (node (lf 1007675) (lf 7969876233336327274528) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646725) (lf 3522861) (lf 13959299128) (lf 1646725)) (node (lf 97318390292645) (lf 139654889193479) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 8855355991966666555450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803303) (lf 127558583386204) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 3178841) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (node (lf 5973368853) (lf 138555109081166) (lf 5973368853) (lf 5973368853)) (node (lf 7584211047) (lf 96766553096206) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 3408255) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 9371765739143089799212) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454455960) (lf 1022413881966198798) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852564533) (lf 972859988790149142) (lf 7852564533) (lf 7852564533))) (node (node (lf 88859811120682653817520134) (lf 138550680018998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 7896044232040197341236) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976446263456) (lf 124805576359972) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140204310257855) (lf 127554087092256) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 11006607396) (lf 1204359)) (node (lf 3288670245) (lf 1117004866700378188) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 8412679166894570913844) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 1044959919931719728) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624270987) (lf 3211577) (lf 118760007204926) (lf 13624270987)) (node (lf 34637770711055) (lf 112161863598126) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1117004865827618892) (lf 52232104501263) (lf 52232104501263)) (node (lf 893003) (lf 747674507984289804) (lf 893003) (lf 893003))) (node (node (lf 3556941843) (lf 3473761) (lf 3556941843) (lf 3556941843)) (node (lf 33538930286613) (lf 123159664394326) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 8855473103149164445786) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510992432) (lf 84672327663636) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1297089471455625232) (lf 15435874309) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1126002723126591642) (lf 8855419034664868462636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 1044959918052671508) (lf 6510321741) (lf 6510321741)) (node (lf 16712130791) (lf 84668569845786) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1351813) (lf 3326229) (lf 127554489745446) (lf 1351813)) (node (lf 3959791659) (lf 138553095938138) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 1135039059573211188) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777095) (lf 811068) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 43433863553039) (lf 3490115) (lf 122059079008326) (lf 43433863553039)) (node (lf 105015105872015) (lf 123157382692916) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461298454544) (lf 8855464088253328293964) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 963853893275631750) (lf 3391851) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930803) (lf 16913268832) (lf 34638441930803) (lf 34638441930803)) (node (lf 8191327264458147414166) (lf 9372063007504822370404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958563) (lf 855765297222058004) (lf 958563) (lf 958563))) (node (node (lf 11476983971) (lf 138550008913964) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 7527082325669036064814) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862875) (lf 15234940950) (lf 140202833862875) (lf 140202833862875)) (node (lf 113643491687329514818043960) (lf 91270202834976) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335889) (lf 3359011) (lf 114354578489400) (lf 335889)) (node (lf 26941055131661) (lf 138553900974085) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 1135030263614275638) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454227529) (lf 1022435876628267088) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 3244369) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 16912924726) (lf 132503030849709) (lf 132503030849709)) (node (lf 712787) (lf 1008926169741606990) (lf 712787) (lf 712787)) (node (lf 16175177957) (lf 7305586271203111387150) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805780631) (lf 3539315) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322647) (lf 6641611587432091074604) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 1022435872064864268) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023603) (lf 84672461881366) (lf 2023603) (lf 2023603))) (node (node (lf 125906229502117) (lf 1026919677798285319) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1135026964542472238) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 124805307924512) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056379) (lf 108862389141536) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384601) (lf 3457327) (lf 14898937912) (lf 1384601)) (node (lf 130304007577765) (lf 100067101294636) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 138550947987514) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 15235530846) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422724115) (lf 3293529) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 123158993305676) (lf 3959873587) (lf 3959873587)) (node (lf 5973254165) (lf 9371927891819419615318) (lf 5973254165) (lf 5973254165)) (node (lf 8523735143) (lf 104463134605326) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805797013) (lf 3539327) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289750265880) (lf 9371783753541599313964) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51133398212635) (lf 124804099964942) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114357) (lf 10066821142) (lf 16712114357) (lf 16712114357))) (node (node (lf 127005338443943) (lf 1080966172666970117) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878448541828) (lf 8855274923874838855732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709555343520) (lf 11006861348) (lf 123709555343520) (lf 123709555343520)) (node (lf 1148555360443547838) (lf 855774093315080228) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335435) (lf 3244301) (lf 11140530214) (lf 1335435)) (node (lf 7046832169) (lf 1144026463994478597) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 8412697181293080428596) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 15234203704) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3359035) (lf 8560181070686570725444) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 8486466156383682871372) (lf 44535523156041) (lf 44535523156041)) (node (lf 909387) (lf 7969786150348663422988) (lf 909387) (lf 909387))) (node (node (lf 12147925139) (lf 3391845) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 139652339056726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 9372026973210245202010) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 7674566191972782178324) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15100813457) (lf 2064389) (lf 15100813457) (lf 15100813457)) (node (lf 173726931255340) (lf 1135030262943186988) (lf 173726931255340) (lf 173726931255340)) (node (lf 53332690034767) (lf 1022407285433204758) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114783959) (lf 114359544709146) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 188423) (lf 3277079) (lf 999895880608219184) (lf 188423)) (node (lf 11745468587) (lf 138553498591328) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 1135009372893036598) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 1022425980218163268) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 783705509597364358) (lf 3162439) (lf 118761215164496) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 136351522422836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353741) (lf 8855473095452583051340) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859755) (lf 108861046964236) (lf 1859755) (lf 1859755))) (node (node (lf 1253401) (lf 3539307) (lf 1253401) (lf 1253401)) (node (lf 65425170178103) (lf 136354743648356) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798001593970114710) (lf 1022395190134030348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 855765297222090772) (lf 811091) (lf 811091))) (node (node (lf 55528894341157) (lf 138550143131694) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298414) (lf 1135007173332877358) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123160269373654) (lf 1022435873004388378) (lf 123160269373654) (lf 123160269373654)) (node (lf 136905708437736) (lf 882793492458700832) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 79791760605869320014184452) (lf 3309861) (lf 491576) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 138554572144647) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140421) (lf 9150620988537844842550) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642313) (lf 15235416144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715087) (lf 3391829) (lf 10805715087) (lf 10805715087)) (node (lf 16174686383) (lf 117660227125306) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 138553095569486) (lf 6107619411) (lf 6107619411)) (node (lf 16980484325) (lf 6493974567954688507918) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563942553) (lf 3424633) (lf 14563942553) (lf 14563942553)) (node (lf 1107989974220161174) (lf 6862999537914772619308) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043033) (lf 1044959917515800588) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859763) (lf 87970996813846) (lf 1859763) (lf 1859763))) (node (node (lf 8412526040113556504708) (lf 1116991671687872517) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 1135033561612337198) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 10738229280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980590828) (lf 8560226086891635212320) (lf 16980590828) (lf 16980590828)))) (node (node (node (lf 1138699) (lf 3260721) (lf 1044939574134423612) (lf 1138699)) (node (lf 1062946280693907620) (lf 117659287601196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027697860) (lf 8855419042361449857082) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835899593) (lf 7231763265011608305676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422773267) (lf 3440987) (lf 3422773267) (lf 3422773267)) (node (lf 12550840499) (lf 16913104972) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063285182484) (lf 9371972927815693402198) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8523735087) (lf 108861181181966) (lf 8523735087) (lf 8523735087))) (node (node (lf 87971266199692) (lf 136348368306183) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638710399003) (lf 1135019267826745388) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 1022399588717477908) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1135043461982748852) (lf 107762206408726) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 127005875298467) (lf 138550947823621) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 8265060178308352278580) (lf 56630687899719) (lf 56630687899719)) (node (lf 811043) (lf 972868785621631014) (lf 811043) (lf 811043)) (node (lf 3195139) (lf 1044925280483213348) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p32495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33d42d78cde98af1f5462b8d0d146e482c2d38cde98af48043378d9b23ea34ac906855f02b233e42d587890dee1f5c64282c30f921d6c3a882e705be2e7c5ed8237074e45ac0f181e906c2315a906ca3f23dd47d6900866f0fae16843a8875b0f9247d4905cd9b1cf21f543e985bd0abe47ba904c15f01d601f2902c75b0ea20e841d283a706ba0b7c5df5203874e2efa8fac5a1008e01245028a5b06c21bdc3c489ef144e0e9422387ed12de25a447e91f4a14b006c30484bf0bca28741f98a2707d216b42ca90a493e71d443a489f323f719e43df4d9b8ea21adc3a486830e5610ec3de49f3a4061d443a487bf0d0a1a0c4f949f583160f324f9ce331c7627cc905839b062e2e949028d9a93e71adc3eb89f513e647ec904807ca4171d6c35b8749185e0cb401a8a4f00fa47bc904c73101da0f32903c19d0799481636182e7079a05f414152038eb61d443a492010cf238ec3e08e3302ba0cb46cd8317185d48063a887490f7d47fe40e8967107547f646e84fca3f727d44f991eea3f3204c4ac88d690b7256442d51f781c601f28fac4d90b2215e28f9c973125e47528f8c5ad19a547be17582e900f947b616b91eb8e0e0afa8f4c14502a614528f3d1d70b1a1b1c27484e7048a47961208028a3c70c341859192a3371f4c386919aa3c31f4c3ce87090fe946ee3e783a51231201e40388faa30346ec3fa48e992c223a249ac6a90e2a460449a51df81de01f2454c8b511514776448892f929624ba8b2c7cf074a45928edc71705860aea3edc4011ca90e463eb87db0e9e0e428b7c5fb22dd47663c486f70fc9475e35e875d0b1947562008630a3a7038406051d18db21f6a8e7c52f06c9473621c807ca3971f5c86c839721b60c2c1869196a1f71f5c3ee87df0e9e43ea8e4c84d108b259442251c790a6205640a805ea1b31f5c362824d049e43628e2c8511133256444c489d921e22728e1c4df0a2947060d085f0a37f18ec34651bd8db61caa8ddc757072146e637887e4a36f1c1c39851b592761aa28d9c7050fe546c63ee874d0b0d46be3cf87f2a32b1f5c3b0830b061a46542c751ad8fae05cc2c585890d8a1d841cc51ab89461c6a8d4c7d704920eb41ca51a784921b1a8d1c6e92345469612191a381620a0a8d0c96d11f51fae3e587eaa33f1bf43f549198f1a1fa2404c8091231454602f915106f140d6084813c8ad31bc43c687e48acb40d41a08f8887870b0c1e1453d8aca01e42b445378a7a1d5429b47e78dfe1f2c3c683a90fcd46763e587890dee1f9a31ac5fb0c69466e1dd87f4877b0ef43fa49378c06181c102480d901a24d435448738d520a6c49b896910e5240e4048902a33325a447e519788aa46562298028a32711442268028a3231f94267c4cf11f9463e373827ea31b24b44b8518b8c0a181c01451898f1616bc3f248c9929623228c3c6e50fbd46164b58942a3071b3c8b9871710e246064b68942a2ff1ba4894517d89b216542bc517b8de245e63e587e690f3180437191289017202c43c517790ea24b64b0892ca2eb08e414d517384660b1414d51718d761adc1c850e1a1c21aa28b7c4010c6945b6497894b11d545ae3f6915ba2b60a6a8b4c6a91202252c49d516781620a128b2c2f70705458e34c86a70e360a3424d516184720bdc1c5515f89ae144a3f2c7cb0fc9457647d896d118d21de4a58876a2b721dc4a58972a2b3080c3858206a2af040409151558092080c3859114a2a70ddc02f9151913620564a08814a29f0c243b1810d06bd45361ea840e8c73012431c82ad04090cce01b822303620772194c3290e9e0cca8a5c049044a0aa41015149829203d408d8191105e451e4b3884ea28b13842c4514381a20632082c107020a1d8a8a0c2ff072144fe09a87a7026d44f617e835ea1ab1e9486a513b885e133289cc5190a3e1d8a89bc1110b0613aa88ec63b0866447289ac6030c7a1b1a899c1b103b607643be832ca26306c40ed512f809644ba896c049047e09041024fdfa2521b1c3ea81749fab0894111827e9fa344b47e884211fbd3f2e7e58fd508323f427e5c41f084a3f2a897c3db081944b621484251f9944ae216842f08fd44a63eb82430d8d4476024911ca24f08741b9512582f63c72000c007000208640e05123847e1ba4890c44f0d8d447e03a807300c2447610380270821446e21784d0a233012c219807ca22f3fbc3898fe090b3259c42c5115844601240d88206a2270aa4888c049044a082245fc965117d443e3e987952215443625d807ca2171c341da87f4a2131f4436f87790fb5441e3e887730fb9441621e807ca20725444b088a2a20301c42b3493d91961aa4404893c913f25b444f50ff8f960bdc3c6838b21de1f9a86bd0f30bbd201e4b68910899f201c4b744c9899201d4267507da1ae163a755d07b1d56118483e50fd8fae090c1ca50eb8bf21dbc36990eaa1f71acc1c850f98a86177a87bc6010c4143d63ea844f0b191f863e886e5089e1f843a6858ca1e725ac48850f18332074403e50ef92de22864b488a0a1db0bcc1c150eb837e184a874c4a10bbd439e3eb8390a1cb153c1b587b4a1c71aa44b790e192d224da86fc3d5085a1dd41fa496b92da25aa86ec80912e9436e2c68761072d43662c690d789ce13a401450d58c061c2c10086488d13168c221840109311a1e343807b0d11) (ReplayFast.packedGroup 6 0x16263ea858887331f5c1cc458f8faa163a2c3c7d50b0d16363ea858c8fbb1f443ee41bb8c0e06ea1f0c60507c119263018648826f011c09b4139808e04e209ec047027904ee023813a818b011406240bf808a02fa060c045018102ce01980b2824700d40914135808e04d2311c6010c45189e30086268c8f180c32346458c061912321c6030c851906301864083b300dc0ec41e1806e07820eec03703b9077e01b81de87e700e41f943f180720fc21fbc03907ed0fd601c83f487f300e41fc43938fae0e4a1cac7d707290e5e3eb83968c4b180431246298c0218a23efc7d10fbd1f663e887d8a46301149185217806e485a310c6d70c41475e3ea91d6926f012449b50df8072437a923c25f04b63a52922c40121711ff63fe800e812f02fc04a80970d8d490e2a38f84a483104430283dd0ec548fe35f824f049a1d8c91ec4e309ca00a291dcfc9210e177484452398312060c04680b2a1bb1bdc31948d1a1ba2342918c0e3246148de11f80e301d20af488a8280a46b0f6c20752338e961d4c3de5231812e0302917c04500920af283dc603040241ea916c7cd0f9e3202915cb110b5e2c72914c7750cf21ef2913c38f0d8d489636981bf04d1488e0258536a443110c250849a9a1b3bdc148902899c704c41b047c78f8e169c2d08cde8f8f338c2d68d0c8f8b1f143a387c6a437139490d521f886210dc1f04ccf8ac2333a90ec1590f81486e2af853aa4331e6c34287bea42f019400c81dca42b011c0248364a40725ac48e52018bf61bec3c881e90c6547e60a59152a2ef45dc14d519b8c0641ea8b6c79513e5451e3ca919aa207221c436c94b10d943e68078f4721db0c6482f50a5806600e425f8488a0ff08e4876507b8cde1e5c49d4e6185860a6a727c66f1c571c0c3964e159c2a41fa467c94b119d3856305907a9c0b16ac3f24ddb806a00cc0c44db18f9e08e41d183829b370b9c1434d95806a00dc19449239246252c4434d5d924225844354d238d761cc25f1c877114925464b084d512a128d62138a3494db440c3a2487192da21c252cc20f1c0d28d65f1805e9447017c5f180a694030eac1ae49f38e0a1fd249dc7030c8523ee2cb90f88f9323ec4b689110bbd1b0e8ae84688d831c1c16f872c8d6f1e6c3df46218c021dd433c86208187030c0198037007248044f986c30d821adc3948281090e19bc2fc87d50fa61f243eb8a1b0da228d45368a0114b226dc22282370dee1aa449d894b1202288c2d6917c937f252c49146b7818600cc01c92010cde27cc3ea87d30f921b0435b87d70e62120c2fc8a3514da280452c8a1b0f121bdc17382df0da211144db89bf046e0e9c354893b129625cc3f685ad1445209601e8965104a02ea67dc8530329236e37b863090272564409805e90ab236c0c788b310a933de8fc805e99e70aa41024cf1832a45b42aa4cd7a4121f02668c8ef1073259441c4ccf8ac601f24a7c969129e1d12658cdbb0682383a657c18f18af348c41e482f92ce20ba5f1d1f510212f7e428819697b703cc0944bd797ae16742cf85a119a92f5e5eb8ce50b5233ea5ebc5ab0b5a334251bccd70b5e33ca502ccf70b46338243ec5a50b4e333a061d2010cde1a1432589f31b361adc62b80c30e610ade15b85910b2a32c215bcd0d0b2e32ba061c7510e921f0435b86c30eb61f243e987d5140a28dc73092030eb2030c1d882b7057a081c0138023081e170c72785bd82b204d215bc2890ea21d243e08e610faa1f4c38887a901c60adc03e813f0abe057c0ac85c119e238ac70a8db11bb6381410e80d706820b441bb889910f9030e3a887490f821adc361875b0f921f4c3ea8a05146e39845eb90a501c601f409f855f02be057467880e30faa1f4c06184cb0b7a01fc04584591c2a376c6ca8d5d01ae00b4051818d103b451c40e4bd79cc22f8c5eb8bdb17be168437b87890fda25bc4b488fd0b2213642bc8447179d42963a887490f82480c35b86c30eb61f243e987d5140a28dc8528e0f1afa0a4470e50a59cc21f543e987590ea208241a98205004e170c2078e4f9c9e14fc6784e4f8faa1f4c3ac87510b86103c29f8e4f163a2d242008b109cc3158c51fc4c700f928de2fc8047008a012451b8a7114b60af41b090a50dee1e244e189ef147e07a42d08e610c65480e3a887490f8238f4502c3a1140a480c03e815f0795480e1d080ed0795319e61f920318cd28161d087d30eb61d443eb8047009229c45028365074a27ba909c2f305ee2faa908c971111f2584447520f8ede48364b0895192a21d12479c95911e5481642691f392ca20928f8c18f22db23cc691c95910a133c63ea87d319f2348c67885a91a11315e3a8874918ae1f02722c7890dee14ec72285389cc346343f64e458b360fec3f6918d0c61315e900868518ae366c3e98a711c8a34b473087d505d601f42af85bc9cf31e3c289916d0c6139863e987d51a4639e42cf8cf09c8b366c90086850fa6315c53887290ac601f407387d30faa348c36084851cea16546664c57a4021ca433786850c9627cc30485f91b361f54360871118ae17242b1855919f247c4722878b0f921f5c0248a0514b6481437b87ed23e6289a722c07d018e039c070848507f239d47308d631afa391401584630102108425c80a3241723548fac967103947c651891ee99f333e42d591f099f3)) (q (ReplayFast.packedGroup 6 0x4c1a97bc3ad25ed4c363cc9306a6171e5498353098a8a1452983c7770f814c160aa8134a607075c3115301a31a480297fc7a30c8547768ee8346a5fb17ec3c8920ca5f70bfc1c951258e02449297cc64b0c854bde1249140a5eb0dac48787b4a5e702c4374823f05a60a0a978c8af1062046a977c0d9238f471c0c652ed80f601dc2b752eb8eee0cb2974c6c505054b9e17b8384a5cb056409d49698d561acc4b452e38e8e1d3c970d1710fe94b7e386824912d14b7634d87e4a5b701c426952d985fe0cb296bc15702694b561da87faa527135c94952d38dc618a2968c0710add4b3e37083f4a59b113c95952cb82e643d2964c6e70fb14b1e12190e6a58b0bfc3b152c391c2243c90684fd06261ed2960c429044233de67b84b2a57f090c8a052bd889e161a95dc3d907e14ae63ce92b78e121fca95ac3ad24f94ace37480b109094ac63b8920ca55f25ac2bc869f0fc94ab61fd8512a557192c1fd8640a55315043d852a78e161902952c1b503b14a8e0b991caa5431e5c33487bea53f0f5420648e39192238a94ec7090f3a10c494dc43f0c814a667f08fd7091e3b9294bc22704054a560dc82029167042489f405f9166017a949c5450a254a46500928f8f62246e48d895aa51b3f9c7eb850f1ebd4a2e0d085f687df1b841f790f6a4df1b7c93751b587d246d2944c093017d4a1e3b9924ea50b1d9c32787b2a507090c1cb52818ae216fa93fc215102549f612490e6a4f73fbc7f387af1f8d0b46408888105a149e632791678da2459a8dac595236a24fa93bc1d7065549d64b79199127d49ce09592719072200a937c77921ed45ae3cc80770abe1f148b587c0a4db024c8e9526b81260302934c70d24cf1e543f9526585ba0b6403e5263876a498638687f8a4bf0bcc1c5525d8c1e496e27d88e5124949662cb85dea4af1e7c885468989421a2292ac0e30189494e2a390cca4a3153c2c885dea49f1b943ec524d84520782925c7730f7d48de116868aa43713648f3c4470af1475617282e300f946d627d88e111fd46c60128134a307042409a51818ed245f62a787b089cb14dc29a84e5026945ce2da84e10b0d45ae3ba868aa2cf0fa430751638a8e1ec28b0c23907152336466913791d2144a899c0e1018944961198938a16340cc31790b0a1ff0f5420850dd8a8a1ec249fc445127d39163e58e44944700ac51150db8faa479a83fc70122c541f63e5916a812f011404b4e7985aa48da6cdc5fb1cf133ce162918299c71f5483e4bdb806e44ca500c78f23a925b63ea91b092d31f4c8c049678fae436a4b2c3a521fd1a2637c868892c317ec86e495f8f32338a097c12f24350ef63e983bc92b31f3c83f4957807e2f6a46dc5fb11b5255636e8d9a92a70124679494d860a28024a5c6f522e52526374916692830e8c8b049198f96246249fc7cd22f924ce0bc91249253146489b43878f9e0e1a307c5f90c1d046e016811a8c6317ec31841c3805e070a0e2c02f0389070601781c087d700c41f540a580560292050c02b0141028e01580a2814f00ac053412b807e04aa094c03f025104b601f812c824f00fc09340b9807a02e205ec03d017902ee01e80ba83db01040f641ef808207ba0f5c04103d5071e01781c683e301040f8440580861012203c043080d100e02184028fd31f2c3f446338bf618ca46fc96911bd247e4b4891e903325b440c41af92da06ba48dc96d1251222e4b6888a801f250400748659282219242ec94110b920864a0882090ff250443f482b928220aa46cc94111b1230e4a088c29003256440048c192b224ca45dc9591175218e4ac8862907b256441e483192b220c245ac9591181224e45a8892911322d4444486f916a21ba1e9c91b07a523b648d88ec91cb246c47248cb9236232a49cc94b236924864a58948921f25844af488592c22212470c96111c122f64b08920916722cc45e48f9916623e2462c8b311892206487888090cf243c433485f921e217a3ffc9670ffd241e4b389069173259c45c48ad92ce22b2423c967108d1ff64b287fc92132594484486192ca21823a2c9570e8922de4aa874490af254c3a24819929a1d12354c93f0d51205e49c86a887a722dc1e941af90ae06ba02fc81900bd204640b805e901f204402f4803901e017a007c803001d2016402800e9003200400747ff8ffe003a924c3e90da21db4236809f050a06f430948fd92de25a447e8580a33f1f2c8cf43838f9e0e0a1c5c7cf07150e163e7838487131f3c1c447ed8f961fb22bec7cd0af916063e685808af31f342bc457b8f9a15ea2bfc7cd0afd18462fc86108c2717e43095235809648d290fc605243d16f602385bca2db1f4c8b649f38fa627ca8e9c04523a524ee301893aa34b1ba48d250a58db64292061c7d1018547b611f91eca3a31f448e851b38fa646ca8d7c7d3235d44fe023913e8c73089431c5155844645528acc04922b1455e01a9156a29b012c8a6518f8486463a81ac0472069461e3e89186a3131bf48c451458faa45128a0c7d7228144c61119130a23b089c88e510b8fa6442a101c049040508160248204840f0124103420b8092082a208c04b082110560258414881f012c207440d80961032209c04b08251fde3e987f68feb1f4c3fa47f98fa61fe23f9c7d30fe51fee3e987fa8413012410441db806e076a2c5c7d50b15) (ReplayFast.packedGroup 6 0x1ebc09c897f081201f2028c52d0a661d8a026c0411dd2010c77f8d7d1af6014429685330ec64f2c1a881b9009a081c03b938a809b010c77f85051e0a18f40208ee90c763c3402687af1de1013e0ca884f105e046a026c04d009e014c67840519e0a18f40208ee900863bfc026804f00a228a4315863b0c7e3c3433283351de21ebc1bb8bdf91322f7a332cd7b1afa4f2c31e80431dfe0134027805300a23bc43d7813900f20554768819509ee214477c88c107aa199430483f494533c140208ee900863bfc6be8d7b21fe3be4a2e945f222a447477386271e1a182c51485451495517e1ac83510ec60f7420a545da8ba0d643e0545da23a1f12a2dc63b0c7e1ef231ec0411dd2010c77f8d7d1af617242ee85d31e063c2c21793890a5e44bc2098025004e0f7431d863d0c7e1d8c1a8813900ee01c4101911b09961b6c39682a328954e2e89f938b026951660aa9156a8af06c40ec5455844a08b43235453860a1e941af50e783ba0ccc115864286170c2c12690e6a52f192494b8640a8a31b841f68628a89f1ba414253e78ece4f9aa26c0df2511512e39387210d8d5126227858aa32b1d848ca4ce38d8a09341278ce2a88f137c2c0540d87d25032a22c78d22f14f769ee895aa8871c0c337872aa88320ac425543f8db24ccaa1ec95b0f691cd68f787338e6a1aac399543b8db612fc3954a018bf62802a1cc77323a150de1b59072a86b055c09b47c98f92479aa19c5bb0ff550c6a0f8714a5231bcc2fd8653252146562c78455232950be27085349c0b1e2c702542d90262f7aa15c6550f6150a62da9144a84f08141ae5425a7ca1842a11c5b52579508617e87a706bd21ee06982cd014247d443d491ba7ca1ec2318c7b1123618c2277d1790d420e0a18fc885121e483418f84ef0f69507e4878946a83b1e8c320541b860a439aa0cc469093a1caaa0bc6670e061caaa0ac705235d504e49c8856a8234dac8bc540f937e2402a06c60f08d2502e4658924a81316dc3f9540784560782a02c43907f1500e1788818a80319a43e153ff85fa1d8a9fec6f10d9a12ac38a53fb846e0e0a9fcc64b05861c5a9fbc7a50ec54fd60d88202a7b31bc43c0865527b245e29f9c22b0d154fc64b989bf0c2206f419553ef8eae0caa9f0d3e112e54fb62da8534a7d7075c371827ea7d3247c4a24a6d94da25c29f3c6550c1d4f9648f895ca7c70c0c08f832ca7c3248438b53df8f3644f29eec96b0fc94f6e27090f4a6071b8c98153d9a30a1c52449d20103d224c4449834aa52b19dc94a8648a7af2e7c2c88b9aa7ab1a144d0807ca7a7042c08693d18f761ee43b153cf819606329e6c31903814f2e086810b0ec54f2638582baa71f05649c753118d561ae424144898d164c44348448189121ac4240485581b2215425853c7861609341cb53c582360dcc44e8834a78703645ef53c19072049a9dfc02b01aa200a391c6b30d8a121238ec7230e3a1b1a9dec77d0c512316462884291031c243fd42cf9022220416750cf81de134a858d0b1219d4eee07484d0a773049c9dbc00b03d54ed635586b909094ece0af856ca76301ec03984d0a75f174c83953ad8c9a0faa412c08510494eae20f8812a7531e9438582010c854e9e35886c504fd4e963739332a74711cc23d86c686c70864017803f028a20521adc3630eae0d6a9d0c1a900aa015c433889d10be07bc1ba864f03894e7e1fc83f10ace15ac00d8681199d4e764978856a6eb03749ba539b8c3a0fd29ccc10f0ec54e5e0da81dca72b08ac0118105064e4e4e30d81dc9047016c02c805d0382217c41a88232723046c00280a0a71f149409b538d8a0a159a9c5c3510ec54e26297840ca70f0014051538590be20d29c0c3d521fe19a41fa48278102209a9acc11b26b204a205ec0810179209e05d9381104d4e0e07c8169025220f44245381a3ea028a9bfc169108a206a9bec08b01ba03029bdc75f0ea60d8239dc73b0e824de68bc90ef07054dde11481dca39b00e48e65375811602ca9b9c4e10a7129b648787b292b329b44ac53719032256a9b7c0f9024d3ee606680cb1f713c9e04280ba9dbf03640678ede896b00b4018802f1e4d12be2578059096938067248e010c5e399a46dc789233a463446d536d84720a7a87fc42d21fd4dae4878970a6d306a40e0536784ea076a9b2c0390066120a9b1c74f072d4d8626b881887330c141cc535f82ae04ea9aec0df01894d6e08d9359905e20ea9abc6ff0fd94d563bd82ff0fb24d4e3598396a6a3086c40a534f860a0eac1c9534d875e4d2e1c983950eae1aec3fa53498da24c8a1ccc3b704920e629a3c44508d94b7e3c087e887770eec96f4d038a86153c68153458f364c1a9a1c305076e49f21b2c20106c94d060848136a67f0bc41a4507d8dfe41f299ec3050756439a99dc43f0d214ce60df876f0c214cde1d583c692d30ebc97189690fb10ef63d0870d07794cd63c1920ca6671dec3ec5331860e0812997c2fd06554cb611f8282a65708fc15f532981a2029a993c1bf06394b861dc83050f424b82992c4d90af54c8e1f48612a643075c198531f9806128460752778efa49da2b2c56520ed45c62ac930c8ff31fdc3fc875722e14c763d18762a6371b8498cc77d21ed4c5e3518578a62b1e543fb5313811600a296ac70d25a94c463cb8648a5431dd4950530f8f2e))) (q (q (ReplayFast.packedGroup 6 0x1cbaaa5c81d228555261488d8eaa8f006c1fa55458d561aec13f487f90fe214aaa1c15f01da4732aa0c4770c2a0fe2a84c0e3017d44160749508813708b4882409981360264363553f81de08b439482ecaa7b03b4269553b88f2536aa9cc301005154de01381daaa6b038c26555338db61b1aa98c79f13e54b163eb92c4a2534a0c894816f02d6462a04bc0e1012d54be2218468aa5b1d343aa87c0aa5710bc2075529963e2c4c2d48b2caa4f1f4c38687f30ea61b1aa92d1f3107202ec0028126aa471f743b9877b157d54868a0877b0d661f62a8fc58b0b1a13842e2551d8cde1f12963c30507564b1aa8dd2cf0909546618283ab06bd545e06f926aaa2b13842dd8586a5231d3c1af40ab8f1e1514948409d8156091404e55138e061902a88c4010c9e366aa87d13f28f21d8aa86c52f026d2356a57848d11a9542e36b8622aa1311e4059539982224e62a83c4632a0b0204a824e9d81923a72a82c0c90145540e370862284e709cc363550187a2533aa7fc48d299d53f62e685730b6153ee0188421102953e669480a2a9ef10c403e54f58e161b1aa4fc085293d53ce21291c6a9d70094a7554f18862057c28e85e70acd53be41a889d06f153b60af856e850f10fca4c427d84fa1acc14354eb8a4a1032a74c7a50d1952660af9498a7ef008c101820506124fdaa73c61d0d19539621c83f4a9c710bc20654e1887e15aaa6fc4330819349e693818ca97b52f408d54dd81be0302a6dc3d5085a0fc2a6cc4790995535e21b8566a9ab035423080a2a9a70354a68c463014552d604180a291ab235c46a88b523ea52d4a67c41b080553360a18caf0251532e0a282212993049c1bb94c7913a2102a62c081019202eaa61c6790dae1cb2a60d3cb026d52fe0c691c506ed52f6417884f031952ee218840ca973040409b54b7845644624d4c7a10fed269e4d489a700f952d600480a2a757010c9d554b38026005c03e54b18022005403e54af883612342585303a3ea4c0aa56c465014518f621d863ca9570f5c1f94091811e024436354a98a42526aa53c43b02b214842b354a58c3a0fcaa51c49301754e6e21c939aa8af088ca2b54a190a20632a4fc48f01755276039807b016600841f8549b82b24d02a4cc03301ca01f2a4bd38302d2525602a94939096208405154918a1e04a2a47c0e908e60244059548d8c360ccaa45c1590a4204daa44c811290f22741b954858082107c317881110ce07baa41c07700f652061fa8025024551fe013802307ea01e4091547d805e051c01f842b26a151ee0a180f9195e049aa3cc52b021a04daa3bc1090b79440603a9100a8eb06841d985c4a8e7083c0d481c4a8e3035ca16546f89a2132ca36c6db090d4a7e216929ea20b03bc882546b803e02fa6c7c0850171361e6c3862f1b1d51a62878db2a8cf247c4954e1f8126462a3e4c4d90f91379e6c28de71c3e0c6c6c554658dce518e3a587d8a8c3118406a80a6a7b30c5c0a5811a9be305040798126998319346604a59a7b229646f84e1781ba385aa2fc03700660a12a2ec8150f5e226c1bc545b81a237a604180a09b1b180430393769b0b37a46c683151b0937a618b83191bd14f6610d82151bc94f0606880d91aa94e46409880f103e4c0e41793909c2f022c05f4df99bf2385c1088e069bf3087c10a8df8a4bb1b2c9ec524181922052694c81d031d349e9e0884c9a4b349c69286551a51349e32786531a4d46fe44f88829b9b182c6e6514f828604a2893c7530eba180c302840f0a7538c673d8e6b0f5e38c288fd11f0bba176c731511f9cb2176472b459d8da20fa492e457b8b3a137c2bd50df8c0218141fa4e6586823672726cdf11b2e0c647164e239bce182c7114dafa45e462a678c0e90995292e341872a946f1f8c5eb8a3694533934732850f1b5d278e300860300f201dc34549d7887a1ca44bfc0ef09a119960b8816d005118fe378878122f1187e3be9302809b00fc0268ed88a67204444e9126857f1aac35982be80a305642928138809b010c77f804d1de201443bb877d0c323c1430f8433085a3c342998ef88c3f1df43bb80411dd2010c77f83591df2187c78685338a663b9c27b83271da118660ac852506a310c42b5405180823ba4778804d00863bfca2c8ed106a23c140ac8525086215ac86f87750f763be419980511e190d46a2c8ed100863bfc27b8ef9085a5164768804d00863bfc86f83d506b218641a88f0c8c7b03b4265461f844e46fa299c7af0c16292a1acc3d507e90d460268ef10f5e278c27b83191df23b9c0cac61f07e9014677383190c16275a026c0411dd2010c77f8d7d1af601340ac8525086215ac0288139004a4f2c31f841080a3011c1ac83510f7e18ec920404d80823ba40218eff008e35f46bd819500f601341ac835103f20144920404d9af635f40218eff009a3b940ab8533009a4d7c77241959af635f40218eff00823ba40268ee50c7a0654778463d82ae0d4c299813a832b0134772815700823ba40218eff1afa35ec0ca80750c7a1994299c533279604d2332c139223e18fc9e5463d86b20d44028876307ba10320cac04d1dca055c0208ee900863bfc6be8d7b032a0d641a8914f00a204da0cac0411dd2010c77f8d7d1af6065410380230372014409c41959e0a010477480431dfe011c6be8d7b0c7618fca2d8f0d2796) (ReplayFast.packedGroup 6 0x591e403893eac8b167c90d51b589b246d2b21c4e921e94c2626b9308a65708fc99595a526fa59060d88280ac7f113c242563d82e6061299ac5fb266958ee2a290dd2c73589c27d44bb890a12ec24356378f321ddc17f923f2c55465e18091969a372f641008d1aac6b1a943a08382ac6712742f756318ab21e649b95597860e565c0fd81b30d7256929fcc1fd27f158be3708482ac5b10a4a16562b85fe0e5ab14c4291025589e32583e321ed58963cb8640a68f0fa49a35607ac0e1402b11c86303dd58863808938ac3f1ec427693e6ac3b192c9d448658092012c32441eb83d6219441f431f8f0e0bc418f561b83d2252ab0cc1b106c1585e0d88204ac2b1bbc32987830c65584e3718624ac2305cca14446f806200ac237560fa40a063aa7cc08301a253e2b06d35b024d013e07a8149009d582e01680310a0157962fd95e4ac13092c1238028a68f14049a39607822a581604f817eac071ddc997556d8efa55b2b00c6d30c1d047e08f83288e4702c439191a2a817502c9a355ff89f6239445b55fda6e256a25edcbdb065157ee2708762a68f16549a34309861200a286ec76921b957e63d28646ab531da4ad455e18ed25782afbc3e927cd57d61fa8480abe708041ae55f18dca4cca86ec78521b957be03c80770d2157b636586550e2957ae37986550d960fa425195e9a7ce4fa69f48714abcf027c08a8186920b2414adf559f8c86567c32455e58f1e483297cc71703c64be2af1c8bd102d575e05895d92bad57862fd87832b41201642f8804abbf1c243ce8642abbb040c09149058f9e23fc482920d11521a941c5431f8ed20c7aaedc43707e156fe2ca95bea787204c9e155d983360484ae051698b2a11148b455d78dd21aec9da944f28be074488655d58d621b1414255a3ab4605d2ae9c037006609f2ae8c175020606229ded3bd2ba2188a984c785261112ee25d83f4aba310e41f855cf804a05d2ae6d39902e94c863be9320ab7b0fa4ade51218db64482adcc5952b71572e3d1893aab93039c0595169a2d256faae3c17b0509571636a8938ab87074419455c1816206228d5c4470b01465637991aa99c7338c8ca83969a7b34f4698864f1a7134ee32a8d3a88fb2d2456b81e9155111d623a847d0d8d56e63b683e92b7256fe26c84450afd56f6365865527ce4fa438b55bb90322472adcd40f0c2556de35595b58d7211faad9c43707e956c637a8716ab5f06240739238ab5b073c01455ab87ae0fc2ad4c7850a8a1ed2ad3c15d02454f26025840b00514a6e2b58351253541c60ac8136a0d308049e443658f4a0d927b7d0711ede144483443df87be13aaad2c2bb23a60b0246ac46311a9568e01084eaab431f3426c894e81571da4055559f88661a42acec2e72b371b743984891868e0a6c43b8890ab3340441328eb2a7df1d1c9f753f98e160aec9fc8642ab2f091c0fd81baa32f1d8418191970b1d0d260a18348ab2b564433285890b1613a4ac9c4550051564627384530b0d563e22780b10dd2121a1eec02707ba54e2ac6c2ff25054436260910cab17114c22a86650052047c0c1558986524e9c13e817b0b19561e32a8a6d0c7d45de0f491772ae9561636c89f30e8e1f629f0c6f10d9618fc32a93e0ab071e543fa55818c9e48028edc70b2752080432591daa837090ca0d557f847e1b74363557d8ede1954ab9542389c2508a9bbc6e9289e4ddc141557b8fbe1f7435587470fe955e62db896d8fbe1ac44b655778da61dbc32a957327ca4ce251fc4c5147d47763c881e923ba55d63269200a7f70bcc1cd93faaae70dac3c387b2a7ab1a0c9ea539f886e4e7a722c5fb1c89438e3e590e291ab035446a5485842a52129e2c14b27894a563ab9294a47f1f5c91f555188565542a66c0f929994fde49b93f6aadf050c0c753cf829e4f3a449c79111251cee34d873aa36b1db48da516b80f245aa679c6f519e54526016914897b7088c5ed555785ee55baa9cc7092a7151163789444aaa708b4aab554f806e553aa4fc0cf293d528e06794a2a923051ca4848278192209a9e6c21927994e0621c9380a50b1e0c94241af8bfe06ba1e9c5fd07a5539e11594e6aa8308acaa954b9887a55029c9c22b27250276228809ca94f0554a5c54a58bca529a9b4c439294918f62f5863c841f083c9b453e78d964f9a500c6f91401505e36b9416a71310bc9c440bd819202f29b3c22926cd3ee60678fb89dbf036c76f49618f122582097c799025d255e0a0895692a708944a9494d8f3625324a0c7cf128124a61ec8928a7eb088c9fa404d807a01321acc42d06b155c621b90de91031e7444046af885e48d2061c6af018545560d89154a29b10b48a65131806e44c2ab7c237074a0e0aa9cc79d252d438e2fd90e3233947961819538a3c7464c8f1816b072d436e0588601089e436c24386c702da05c41f691e4a65b0b5c996556d8cf60fbaa28c77d03ae2524a288245048200a4181811f066155aea6d8640a4ef0bf493b55698cf21dd435b5567887e15ba8e7d0d50402473aab2c22903b1558e1168690aa070fc4a8183f4aac3109c06d8802aabf10ec2b554e78872539aaaec07b00ea09d49b3801f0165556e01f814710254c660ec931903b555663ba8622aaaf1c9413b82ecaaab038c93555538c3a0772aa8c22102a6204aaa7d13128ae1df41f7554d8dba)) (q (ReplayFast.packedGroup 6 0x570ea1185b5034217c42f98557099920160bb95c300f906ae2fc876912e625c44b789bf241a22848b3934909ba136c1c5865d0356070411e880497c31bf45e74385adc60e143f18335034257fc5f055618e2e1c54ab087b0ae1b06841e6570b879a452c1e357098206569ab83c4bf0e654e763818644a40317ec9ce9200ae0b19c43d1870308121902b19c4bf0be557fe1e683c72b170b7c1df53bd8c7e25c44878b1d2b5248be1b58ac0930317e41f495fe91571bf45864385874a18fc4b788a112e2243c447897312420bdcb7286f1061e508c2da84e10f961e1c3b481a12d4250a48b9959102c205b43588965070a250434c86a5047a08ec11b839f2c66483445788ab0ca6198426e84db10c607b41a5803f0ffa26049de8a4c97c30684a14917319da058437e8965047208dc5f08baf0d621b14a2f86b905a64e9c91781cb2b1558ce3d887150a8258cab7ec6e123265bf401457038f4614e2b80c15d06595bfe0aa813898eb1bf463a56fd87da11fab1dc7692c754cfe1b5933e984f309cb2e55bb8ed217e4add53bd8efa4ef297cc6cf058a4be44a5561f921e1da42fc961e99e7194c0f48cf2ac3f587c906473b8c061ceaa0ec70b28395bee38187a30cce1902b7cc2f707155bbe8c38b36add35604a339278ace31da4b384dd5802e5ba20c9c5fd0bfe064c6ea56b3909a0642acec6db05ce2554b77872ca1e31c0cb5949558dba0b9c396959d087a02c4261895521e20f3248dc76907d2246ab7bc6e70fbd5bd615e81e3068d5bce4b896f19cd24832b71d6e316662cdc88487df0dca2c1c59795eb15ed5b1e3a686b10b195a6e1cd831eac870454b6355e98caa57a286dd69b21b540d609e90352c855bbe17380b12346563c4aa82412a815bb6442831ca6cb1b6c9b253c9a7921922b75c6ab276a121c21a84d0add3018c09156e780e20bb2b6fc2e723495b5616996deab7756ecafb56b582c605940c9531dad6a18fa39dc4e1263913be227924f0e9a161a18fc36b074a0bdc3c087cf09de1cec18f47e9874a0bdc2c3858d0b360584b6a87e8adcb5b0c31f554585ce5512b71d6bf166d4aae2218715255612620c9c00f10a606460c8805503255b862fd96e0a7f3091c9fc56e18ca65942b59c6d72d655b7e11f93eaadbb46ec98b89710d364832b6dc4d92b4248344b788a3237615cc1c5561f8ed21954b0f56d989e2246e32a891b27cd5b5e3e782372b8b110cae252798ed249e2b6ad0ef07155b4e0f49614ada31e048dc48b7916e150447284fca62f1f343f28971262e25bab28c76909ae5942b67c6030d0e39eab66d13106c135766ae9224ac77135cb1d5627921e23843b485032c4e1ec2b65c3a70c7d248e0df933912460c8a8dfc2f3046e06fc1c491bf06455b2638187a52d2946de16f91b6ad8f151426b876911c2243cb6384fea6f30e9c37f823926f15b1eb1390dca3fb1da426b8545103247f2188c6550d961e043b4897312e25b0c4df890f0c220c443d956c5a41a23fc2bc56c38caa17e43c087cb0ed225cc4b889bf121e587c90655458da24c8c8b381bd0c96551439656c1ad622472b5fc6d90fbd5af61c496bb913e2472b5cc2fd06b95ade1d9957aad6b25bc45093faad67199c39656b18e02110c40656af83320f2ab10c4472c415ab63d085bf0fed5aae62b812ca26f44dc4b856a98d760a0ab53c6d721ed5a9636e8280ad470fb41f043718ed2154c1b887b4ab275644ac98586ad4305c422a858e83f707ecad2569f8c9e2582b4ec6dd05055a6e35d91a2ad330e9cb3a569782e64d3ab4ac7850a8a135c474890f0a264aac86e5069847e0b4c834569381d65a4611282ec981b1e841d989f297ff30345ff4309860e0c22b47d37d05795a36a8a86b92cb95a2e368967ead0f1b14229845528be00a2613c6b92d0d303661384a318195a262dd9414a77b56b49de56858fba1d343a79684ad0f13842dd858ead0b05cc1cb96838d8a1632198c037006a0cc2b40c31f114550ce3cf9432acff0fa43b488bd11c24c8c8b381bd0f5e0ca408a8502acfb529c5ed567ba4ea1fa2ab5c7032ad559e62fd86fb03d221ca8c8d191127d480e31f92032bed55ae333956b21ed506636883e9088a1c1436c91b30b3624fc48089bf1192459c3259418acef3d4c86584f7214d18d60f48634acdb16b490d5317a41a466498b56658f9659b2b1ac4d72cca1f3c4509634aceb1bfc8bc5609a3ae58242c656738f4a24eab38c65527ce13cc3d851238faa1c1c891566f899e479a277c8a309dd59b639d8745241a22a4277c97109dd57868ce95e112dd1cee352873aacd72ce459085ad160d59a6844908309ee3d1a052c08101920292abfc7072afd599e21b856e89c714e429b84e3081d469e3e9870d234d59964ae95a8acc7113ca8a56618f3e16ec3fb565f8b364ae2b2ec5bb235d58d6b1a894eacb7199c397560989ce13a4b0486c6a6cb01bc01c803300d251bc9b2512985fe090c89489490396478ab2cc43507f1583607981412c1949c6938812897532e8c3278ba8acaf575424354038f0e500ab22c5912c89595617e81210659594e3848640aca31e149b890dcac9f10dc1fc564d8e0224f649e952eac93165c2a787692bee1954b2489bf0e7a258c3d8564ba27214f2482c4d9120956b601c80370c514ef6ad693bcac931da41f4925b2bed) (q (ReplayFast.packedGroup 6 0x9ac13f832112e625c4487897510120bdc1d2888f0bfe140c30f88c7125e1f3c19a8951136617e4ac0920d09aa153cb7284d70f621ed432589d31986331c65282e72b964fd4ac449d38b2e5a2a4d9ca4d1976165c2a784dd0b4e339a4a8cbdd12a22f2246fc6a72e35187e3c381ab03260c844b8890f21c9140e0c9878712e2243c281861f118f06ac560427f83560e943c3896504fe140e1b581930f0e25c4487854f0f6909fe0c981ab074a1e1c13f86092daa231c60886fd0b4e12848bc89751012153c92c427fa5e606ac1d2878704fe237c2818965a2f21bf458845038bf20b4c979819303560e943c382f70f9e25c4487920d0a06254636889058b2e17f2281c23f0b92153cb7284d70f62331c652864b0c9e1b74383954d1986140c14148df83562d0213fc2d3047e064c0d583a5185e301cb928c370dba1c1c13f828306665a3a463c23f25e60b4c65d93eb180d09ae0d5826b165522a6381965a89bb1e1c3d887b50f5e17842ef80d90852137230fc61f0c9645f243fc87f031917f6487895084d707b40c9d6e304d6064c37883a50c7e25bc17b87870ed25684352896502c605940d08971111e17fc0d5899f0bf917fe020803f069517f62ff85fd0ffe213c0c88dde8e8b17e436888de8a0750742048cf086430e945f09178832706ac5a687690f0e0e9417b826b09b25994af096e3032618240d587cf0a0606843a2970f0b5a111c4b8896f110a223c487920d233217fc6ef858103220584427818310b222b408a839f06d655cc1908347042a070a3a2cb8705ce43c46754503adc609ac1d282f72bc2064c0d5850315fe12fca0b8b488a0709ac1d287870b2a56d40d58b10832709ac0d583a50f0e0bdc3e787692dc613642818b410bf256843a2881912de22a446e917923761a842cd838b2db6064a281c1a109b21f3c2228595120a59bc0b08ce70bf20fa43688819118e2374b03846c8327582c0b0816502c6068457f963314be064a135c1ab06f609aa0d5c1ab03da44244d983a50a0618fc4b788a103561e1c17b87692dc65b94ad091870342283c50586a50bfa17fc6ef96b5071526ce1d285030c7e25bc0d5878705ee1f743b285951ce25682281d109035607b428149b18d72121a0f6c7870ed207b246fc7cf0dfe08e449c45038a06461c3ee96bf0fbe1dec3738c032d362df2281c1ab074a1e1c17b87cf11be140a4d7c77b0fb925de3b382f706d606fc9fd839b2dda228a46fc7672dc61654b3d84d90342166c4c085410be1140eb5f8b3c863f0fa436887670f0e0dac18f87b512c625744df88df26460c6c28149518a9e59fc3da41ab92a206ac1d282f72dca44243ef87dd0dce1dec5ca931d183d25460d596bf0fbe1f74373877b172e5a6c61048ab8ed655ca26ec36f06da471a11dc7cf046e1b3c49c41ed85ee1f3c2c885a109b25b720d5d72d221206ac3f08161047607b4b71423b835613bc2cd91bb12e2243c3c387e10b06113c3f482370472493c3b295f12d7e5cb4b71854f0f6a0dac5b192f3177106ae884972d03565b8c0f6816123ae0e9431f8971121e5b8c3e887870f520bdc3e783350ed2153cb7287b506d62ae43bd93a526664f8c358858d0b1613543b084e1241a592c195813d1b5244c41a08dfe83db0bdc1d2863f12de22841c58237047608f435292e7128225c4487888f0f0e1f3c3b4854f2dca48343d887b509ba136c330865306d60e7c457886303da0d2c01f8801135e4e944e941abae5a5afcb7191090356058445586b10b1a1d343ee48ab8a9e1da41d2878726661f643a685890b3646ec4b8890f0f6a0dac6018597181d06ae2a78769074a1e1c17b87cf11561ac437389510d4208dc8bc89b316fa2e8c4d8897125ea06aa4a8c3a505ee1f3c1c589650fd2228c34d89509157153c3b483a50f0e4ccc45582310d421a9c11b917912e625c44df88c9121e1ed41b58c2d18062d8c2cb924891570e9417b838b115225dc455542b8ece50aa455c3a5115645e264ac4a5095632525fcc4ab17f1303eb8c8c03181e5c844ba56f3adc6153c3b487870f520bdc3e785050b4a135c29e96f323755cb61d2878705ee1f3c884896d2d7e1f7c3ee859b0b6a1ac4373874d0eca46ec3f489710d4a08dc90684d7171e5b945c655b58dfa5c3cb37972d12e549d636d84bf087e10dcada943a916f49d43f641938306064c2f88115116d59beb8785ad2cdd5cbe5c393fb18215cb639f96d696b30bdc1c58941046e2d62b95c7670da21842b94c23f0e0e0b5c15d5717897e5c5ab93c65314015c96255925cae470d1c0f181baae432024874c5a721d15c762d384a50bbd5c6631f91790dfa303ab87c6fd0b5a1fb2affc6fd0b5e1fb25f0c6ff17c14ef603581212b5d09aeb71826b2e1e57fc1d293bd16995c3e59583352dc65c64ae182df0fc65c72ae1c1a10b6a5c3cae1571f8d621ae439643858f461c2c321426badc60e141355701a57a5c542f8874d0ec25c02135c26b0fc60cd4b8ec3bf2e2157fe3f18335034257fab8dc4410fd15c66b8696e284d75c3416982df05860e943d48b4d0de218fc5468973046e1b3c436892112ca1c5c38d81610c96194c24e81a1030a060c2fb809f02420d4413581bd27de0f1c154864716915c5e36d91b6ae2b17c4aaf85f2870b0e14595571384de09dc363571183420f1ab87c0ef0be5) (ReplayFast.packedGroup 6 0x13763cf84dd0b225b8c2dc81a10fe64ae42f886ab0a821f7c48285fb169124163b4878705ee56844ae87b1100f2d243298b4c89bb1e1c17b87cf120a5b8c4b284dd12ba46644bb44dd933e268c2a787691622167cb22880709b925deb228b1092cb461c88484c912ca17e472e8c95167925962a784d90ed25684906895d11fe5914586942b16112546a189180920b1e1c3b484d90f3e0bdc3e785b925aa46bc95c86ab0fbe2d345a48aa90ca64802350c6a1118d237e17b8db0918f064c5aa47e99032257446e873bac72460239ccbb1174e56ec5c04737987230c4353c5f926e250aa350d6bf032644245899187169e2d0caf58b008c3f26bc8848c39186256ec8c38c088bfb16e4a0a450381e64d6226dc23907050c863669194863f2e0c5c78b8d2bd62de213fc6f3094a57b2135c7692c6908f66888b9712ee30820f6c241040506ae16b872e8327064c0f6823d03562caa11ec1ab0f0e08f4190827f063e1b4c11b83a5035609ac11e896f11422d640b087cf05ee25c43b387870bf2483426a90f512e6064c26d850315fd136e2fe8c98863f0e940d5826b047a25bc4508b5902c21f3c17b897104fe1d9c3c385f9241a135487a831e84ff0e944b788a1035609ac13f823d16b205840c985c9089e1f8ca8f446fac16137213fc3a512de228413f93fb046e06ac11e82f70f0e25c444785ff12ea2024487897303261f3c5f0846f09b62bfc2d388cf066a140c25084430bf61cdc24c83fb0c3e1c0c4d986d70cce190432293f50e8e188a30fca570a9e165c26e44db835608f45f083a504d625bc4508b5902c225c448788e112e624bc0c987870f9e2f3c64c8ce72e5e1b5c3be87690a9e46042cb96272c761ed432580f519a60dbc87b84e102360f8ca6d882d09f65bec45f873b09b633aca67863488df2f8449085c9099211bc30f8bc9198e0b143678693894a1c6a30fc50309423972237cbcf19da3264162834789561b3438d427f84d606ac5bf89751012064c5c385a7094211bc353423d83560e943c389650f9e0bdc4b8823d0bf21e1c3b3920d09aa25cc3ea81930b9209fc38382df068e113c87a87e926ca05c40b682311b5e44821a3c97305ee1e1c1d28971111e08f43e785f90ece483413f890f04d6064c0d5861f0d3208dc5bf8347120a2d9a1a3c7670f0e0dacab983470f6a4a1432581e30a8e2eacae58b908c3f25cc11e87cf05ee25c42fc87870ece483418f86d30356187c64c86fd11bd187e11e86d3074a25bc45087cf12e217e43c3897304d6064c0d585030bfb1d9c482972e863f1e1c3b3826b032606ac5bf86d108de153c2fe831f16cd09fe26a826b03560e943c382f704fe113c3f482372dca2eba13fc26b03561f3c13f8baf046e187a11ec971121e064c3c3823d230111ae3788714847b25bc45087d504d6064c2e481ab074a1f8c17b823d089e11ac383951f02c20e2c1188237224218045d2446b847a113c3ea826b035611ac1188237175e2e9432986010dc253d45d5446b8f52064c2e48787047a113c4b788a112e21f541d282f70f9e0e2c3f481610e9a13543b0875d2892592c3b4854f2de108f6325896f11421f54135819303560e9417b823d0e0e0b7c235846f046e4fec1c581610b2e32ec50d8a1d180e1b5c3be872f2c1243dc229843507e111be2cb8b7e88d708f416f87070c9625d4404896f114225c4135819303560e943c382f70d420e2c0b0846f08d62dfc65d8a1b143a4fec36b854f180e1cbc3be849d2c4e177c08a859b232e0cb2237c971121e23840c981ab0f0e1d3426a87610ed2153c27e87b5022a0dac1968ac088d7064c32582f7074a25bc450838b02c206ac3c3846f12a225d4404897111c225cc46487cf118e1da42a7920d09fa178c34a811503165814235446f85ee0e944b788a107160584325878712e2223c2ff89751012243c4b988c904d6064c0d587cf0e722544463873b0d2611bc2358469084a153c3da85e306de0db44e9c0d1238d254624e84a10e5e1b5c673473b8e7e25d44048973118e24e436a854f0bbe169c5c346a185be1c1c3258975101225c44478973119e09ac0c981ab074a1e1c17b82310d4208dc5d28b7f0dae1cbc5c3849d0b4e48842ef80b50f5e5bd211ec64b12de22844b88973051209ac0c985c903560e943c382f70f9e08f41c581610e762544378865313a62dfc66186cf0ed2153cb7988df241a3294734941d0a3a45124e9c5970325237e3e784d50e7e237c49c49518b2e331a39dc2f7074a25bc45081ab032609ac144823d071605848b2864b12ea20244b887870f9e254439d89d30cc21bc44b98921119225c425586cd0e36282c23586a30ed24832505c08304be21ea39dc1ab032617243ea826b0f0e0bdc3e78baf1a62298452e969b0ed2153cb798c3725fa4834682877d1a7239a439d941d0a3a465a4a8c2f7074a25bc450838b02c206ac0c98975101225cc13587cf0c3e1bc44a889d38a9e5c7464c49518e7e135425586cd1272231e220858f0b361a9e2a785de8c3f1cfc5d78cc719da140e37e95c4847b25cc49088c90d321a84353823d046e2ebc5bf866109561c6c43d859708d509fe1d282f72dc909ae3b4826b0faa064c2e481ab0f0e09fc19085030c3e02c4374844f2b1e4b3421a90df07ea0f643f4823123461b1c17382e52dd5187e3c381ab0326))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea461d85c909ae0bdc3e78335180e165461185b72572498c2f89715186a2eec03b815d2bca0e8c11c81e90412228c1c58fb722923cc2135c31f118e13040ea823d0f0e1ea417b91092d7e1f7c3ee86e70e9a1cdc471957b07421ce41b595a904d6258c1cd89bf14f62a24afb8a848e732ad42ca8ab08e6f0c7c2a284d7118e13043b481930f0e0bdc3e787390e6e0e6c1b58e372bf90c7e46381d5047a1e1c17b87cf063e5b8c2a78597194a5afc8848ca1120a327218fc193047a075426088c716c60dac3d4833512a2068418f89810b6e4ae493197151a022f4403b81e90412407a18fc23d03aa1304463819316c60dac4a887cf2d7e44243ef957b0dce0e8418f839b27f638dcb404b63983a2fec2ca8597182a5b8cabc8c1a918f231c26b87690f0e0bdc3e78b6306d62576ad4895d1c5e253a5b1c4c1230e2b02463c23d118d2d662db92bc95eb064c561495587362ed2260c1d509825b8c2cb8955135e2bfa4aac4c12dc6153c3d4823d0a7a25543b4878705ee1f3c19a95f11cd22bd481a8f8516b2135cb28894f0c96239c4ae8b8d2b52201c1a087050db61cb4360911120652d6611e8b1c95eb07543f4c591165513064aa823d0f52068426085b72e021fa2260c1d5135e1304559cb2b0b2a2bfa3f4c1a10fd1260667a8595194913063d4823d12aa06844d78b1d09821c1425f97170db650ec2fb87310c9610fc86e856b078e25740ae83a111422d6419444c18f5208f40ea8955034213046ed859b0f0e26bc58e82f70f9e15144d28b4d16225b8448286f316922d04384879d23c25a54a28910b074221d44a38a8d25f22aa2260c1a124c617ccb8a9633098201dcaec896585da0f324aac193135e2d52471c5b703424af42f997150c3f01e44b241d5847a1ea40ea853d2dc6153c86541d583aa135c26c861f047a238c4aa8c1b06d641d24aac7df2af2422c3738c1507362e2a471c23d0c3e075426b84d909aa1ea44d78cf50b6e068495e87e98be217ccb8a83cd087601c49de82e70999145e11483cc83ab1da43c382f70f9e2d9c0ea8ab311c61da43c38b7883ab2acc0ea861f11c608f43b487870f520bdc3e7833516c65b8c29e8e69129e2064473895d11ba1ed43d884fd0c9604541948af512aa1fa488a90330682145c3178b4892ab00dc32587050ed228c467e89810c9e329468089550f3a44c449d4af58dae2bd25b1c1d50c3e238c3c382f70f9e39c40d087050ed2253c40c895d11ba1ec427e864b022a0f34a1d832905ce0bac01b923895675afc0ea48e383aa08f42a296bf1639075611e87a91566238c29e8b6303aa39a43b4878705ee1f3c4a78b7883ab2acc3d4823d11c614f45b196e30c3e1e1c17b87cf066a39a45be81d51a092df655987a9047a238c29e8b630c3e1da43c382f70f9e0cd44a7965123fa239c32581150652201c3f4c7090f3a594c32183fb27ea144c2cd92d483ab1da43538cfd0efa48344a788190fd224544ae88dd0d561b843d884fd194a192c329811509560ca468085df03aa073c3ce86430b364b541014b638c3e08f43b4878705ee1f3c7349109129e2064473895d11ba1ed43d884fd06d6192c08a8b6316fa2e0c5bf8b8d8f3a4ae4b29859b25592e0e329864f18592dfe61586a718652df660c86a7182d2d8e88483350ef64e9419493e3226240cc1a0813d1f09238e55987690f0e0bdc3e78b631ce2253c4718b7992ba48bc3da48e391c61f3c17b87870c3e2acc5b181a10ed248348fe88a3022a0f341e3832907420ed45acc189030609d40b08b5891c71f3c17b878715662d8c11e876911c6306c1b587b512ba2d9e738894e91c708f44714b6383421da43ef91870dce39c440c88dd09fa376c08a95af07992ace30f823d0f0e0bdc2a288c711c62c743b487cf0fbe4424373957b1ce20e8490688a3063e4fec55948e3935e2c72463d187163911b6471846c8c3f187cb5f88c6963f12fc9454af58efa1fa62a78769129e1fa24a8c23d03262c7a30fcaf5047a064c30f84d71a12341c653910919fe57ac66a461f95ea064c3c382f7118e1f3c88487df0c3e1b9c4a8908a95eb461c463495187361ce236fc6df2b5908f611e968d12a1297e8d186bb2b39283e1f48a0e94af574c3ea90da92a325444634a4d8c9e49e49f2918092a35afc4a847fd8ffa558250ec07525a124f6221893c941f1284a9749778b2e33324a8c8c712ee5b8c2a781930f0e44244a88b131686282e36589b38caa50aca0f888c92ef08f48b986b10fbe231a4b2c071099925460c98b4e92271bbc3298950911b1bcc25287148d431bbc38a446f8dbe4cca11ec6a1047a11bcb5f8b2a8e77243c8c0423d911a1a84237878705ee1f3c11e873b2dc6153c2cb8905165644248c38ca8920b1da4b6c86a6847b3474abd91090fba1f7c1d0877b0dce08f2446c88d2dc61a84237890516562234b7186a108de1e1c88491871646153c48d8af4920b1e7c3e78d1d2212461c8858d111956336c5e985f90da20fa4250844304725932446c6a108de1cee2dc91af0d561f7c59545ff8dbe1de42a7876911c2243c39d44dd87c6192c937446f8f3e1da426c84dd0bfa5b8c2a7859113e60e84a0a859b0bfe1a8c73485790a3a23fc8d08e5311c2243c488804308dd17fe3c3876909b216442a782f70f9e568440c888d1226257446e85ff08dd) (ReplayFast.packedGroup 6 0x2102257d1a1255d1126b228441899e32821bec3a722910be62a796e2835b1b4c89240ff937e17e436890e50886449454640898a661d14220896f23324c9426c857908921d9464a85f9186a1e043e58971241a03fc044921b127e2384b0581ad0cba5b8c3bd837d05f21c445128c99100212fc46b84af21850df62998745088225bc8cc88e324361dec5ed8c4c835b1d1426c853306fa30d43c08c950ef61d942a88a0313fe322cb6886cb0de2195449d96c314da25cc4b8896f0aa626fc490890f23324f9c30893250af20f9c10c81ad011203fc3fe4551986a1dec48f874509b214cc61a865d0f021f2c64a85f90ef60c3c3b2897312e225bc4df892111c248348cc960b264a24fc2bc921b011203fc34b869f08924bdc4958655127629b438a87170c22154406d84b1043a06b446b885b1002070416289c092571dec676491fada22d322c7caff24f22d22299c37d0ef62bb42c785950a65163e64a8c350b1e1dec5a6877b15fe1d144718c350cba5b8c852837d0f0232542fc877b134a335454686d31622111c3e58ca112e6449489448e386fa1dec576474586fa1dec2998aec8b1f30acb6845338ef62cac1c5c74d0715110661a878106fa1f9437e86ff22810e2e0b996832c550e063a6874727d90df661a81930cba5b8c3c08c950ef61d1c1be8ad715520ec468096b91692078c32786f70c6624ac496891f12e249e4b688aff2e2e2d321becc95186a0df43c083a70dfe1fb43bd8381169a30ac8454387829e065c8e28372870330d432e96e303420e9c1be82390f021bfc3f6896f11420e0c1c380ff12e621dc64a877b22425c34161936d0f963f2404285f90322032c42691f3108a3c9c0b496210da62a321bec77b192a30d41be81930f020c3c3b2899f13460e042998b4c87031dec61a819315ae325432e96e306fa1e0418787651b5e2aa437f82390fda25cc4b8896f11c223a48cc838b0e860e042208aff0db612fc588858f23562caa2c7c44f284611fc58e83e30a8a4c24b0684fe888330d43c086ff0fda25cc4df8c950ef61d943a390e524f22df45b38a8d1692096c32587031bfe190a1c5c8a1047230d43c087cb192a17e43bd87650e9a4834ad084d707162cac58e8161284616d42c78aff08821d121bec3a1074e0df45548cc711c62d328a4c23920f914ce49d93e12b0e49742a885530a65331eb6196d08a67087406d853292771e04b68936b2855197661a8781198e197449d8c350f021dec3f286ff2251331e49d8c350f02331c3f287e70dfa450654c92f715b944a657692f71551331e49d877b12de46644d089a515da2c44b2292a3165524ee61a8781032644a432ec97112ea20244878c35192a1dec18787650e9a1d1c4cf89a11346269456b854f230250ac3da864b0cb6193c32e8b4d198e2d242c885970e065a5449d864116562bfc58e81ff0816199487a5129986a064c3c0877b23b21f9437f8b4915ae3404554512185ce0f32872c6dd2a89436e0b095e6927b0fa449e5069875e27ca81ac4bf0bed140626c83e90b2a140270ace15200539c6079814126b539762d6919e9ca70fa4a058b7c9bff078c83e4ddb86f236c642e889a9b5f0ec4b884da9834217ca69ac64d168d1b0e365859107d2111449f84ab0d852f6e3a78747266e0eac9a7817717b534c637887ea864f113ca8a874d21ea1d3c3a383b3227a5ae4193967c97b72f6cb5c4d0981de1332683c0f51a0b0524a5e488d89b24d1a402c64d11190c9e05892cd2b1e10d44028189064e04848ea827c900b06640ce8804971f1c1c5c74cd58dd23352680c3b119b533fe219822b0d2133f69fa81d12b3d336e3a787472be51c9639286c699ab575c8944cd386e62264a504cc78bc2177c0a780d929111fee1d791410d761fea661c7052811231e3a687470b6e231ca044cbb8e1a1fd2654c1d5159d329e3c1928f12c13296290853c97b74b1c5ed4ca18dfa16b43f24c9d875e4b8a64ac77d0ef62d02615c97312e226fc4878c2a986f2aa41628a8c986b1ddc3bd8b5094db1e0453696d09867194c3268d34985b1dd46164c2f8cf21cca616c79523f50c4618896d098571e04b384c1fada212ac86b4c1d927e503c5be4c1b8b7246bc35587de98330b9cb4e4c178132573260ac48f1f05303e2b885050b8d301e9be8ef493530ecc4d448fb8942168c47d4bfb8b4a1e2c8dc4bdd8f361f025e8c7810fc92f3e1788771129d2f262d09190854708940db82a304052eee86e936b1c092ee641e886327712ebe04080b8975704ec09a879927952e9e3b987d8974b412c79984f720892e8e5b383e928152e56007884b02cd09ae36d826a97231804b674b8f8faa44825c6c0cd2a9122a636b88a897171e2caff4b7f876241a25bec76d26912de62da963096cf1db48b34b638da64ce252fc76727e1283e3b592c293030b4c1e6495d8db61cb24a8c6d1141d24161e682e72471238e16f83c4918f1ae42c347398876132a39bc79d2ca50e161738a5e863f12fc2428481276a1134a72943a83ef07dc1c2426b897e1cc211ec22b065107563e782f70f0e08f4260831f0e720dac2a284d7118e07543b487a904d65b8c29e85971cd2301c42b88192d7e44244df895b180659c4600426b8f9e0bdc3c3831f0e720dac13581a10e6d1ce626b876912b91cde18f88c70982075411e87690326)) (q (ReplayFast.packedGroup 6 0x1814208528f85f2155249bc225055624da942c33506e549e604180d3014149be04080a0a4c70abc944522181ea488292ec5e50acd2ebe0648baea4b303640c7524980820854407522f8ebe1d2c1968d8ca443052408d487f829e0b3606b887f0599484606580d71add4806327864d16950d2e908834a96e70dac5b951fd808a012416051fb8686368a8fbc6b50d5a1cc407693d49c3f1d4c30086030e96387c3df51c58c06181c11282069b2f365c6e451bd8196324c05c4e658196363c649d1f3187721340c649559926255461d4da19b4236cc3178da49b2f39946e24d879b0e365a8ddc6010c0a57c41fb4e3f9b9e37143178ddc9bd738fc3058deaa37339ec721860b1be946b66e68ddca14b34cc8528c38a357311c66581d518e146765b196bb27f5465e21384b8a32b10fc8ca473d8eda1cf28cac22d0d1945f63008607216545be1138204a2cf10fc3465165844a24da8b1c7530e961f02712cdfb0c5e38928a4c1f5045d37f623c83f29bcb37943058dfca2831d4c3af86030c0e0d7c4a9937a9b9b37346e1512186324f123bdc6bd0d5a1dea332c6070c0a1992872c2f31031438e3569462a16f12ac5d046658cca475a859c22903b542960df8bb09c8337bc3058e409fab12141fb4e1f8f8210fc91b4dff8212387a6d7c3170632402a69cc43b09a1347635986bb0e591fde2dc87f69a0303440a4818c99ff10ec51f856e99e710ec8fb4ced9f5a3a4412e8fba99ab5b8c59a4cc79fd6430c2ea90d099873fac86585dd218507fe01381ff081d32762ed85d9217d32563c085a10b221da417c84af2879322e17c87b498ef1a0c342807c986b4304783848f216530ae7818497215d2f8e86290b7091e3c2a5edc4e125792f463cc856e978b018c0338566977f1bf45e848058d9620125c3c06300ce15aa5bac7090f3a2192599c66f2c49298e01b94b680a310c4a758050949b1e0c52649b395d22dd4531961113652c66023804b0a7d26ce4d98b330b4e2c32531cb7515d226cc58c85af161926ce2cd8a6514c626ca5bacae9075e2ba42cd91ac96b3099c0504a5d828e4e0a512c34103dd281608093049383012ca7b49b382e6338a4a8c59712a118c637d86308dab1bdc11b86d521c52456373824326c61f6247dd0ef0711104621784108a6b1e3c29a48df8736548a3fdc7890fd91fce8eb87d50b12163422984550b8a0c243d087628efb1364958477b8152121a346c6030c021a323bbd1e104091bb61d993a50f420224b5c832b221244c232ec6490c860f6ca6f46318746237c0f48be30535163e11581da8a6b1be48b744c18faa57ea198c08906610e2e5eb8a04864f44c43248cff0c850226044877b064e163c56b4327986a1dec26089c115d9022632e8c350a6a02243bd8747064e1c4431886ed07162bb42608a2515ad1bb628287050b7e1fca318c089064e1dec3a38cc316550c9e3b28c95186a14d4044877b0e9a1d1c19396e30dda57ac3188b5916551bb62a28d1d0eee16dc95b43278eca325461a85350a8a1e14044877b0e8e168c5058d1d14ba29843bb87092d2a245447d863125460c9c5e2458f81121d1c29a84d7186a1e142a28c950ef630341d996b9227a163c3fb87f503c604942cd86ed238623ac497877d2a222d223becced2c2a33aa3bbcd390aa633b229acc3517b61dec6398bdb0ef62b5c61a8bdb01121dec3a385350eee31dc5e2477781121dec3a39069169914d661a87870eee0be4b718bbf011232543bd86cb0caa1bd44d9942b12c6248438b82c50a6a0ebc95f8b868eef30ac5df828917b6022461a8c950efa1ddc3bd87470bfa16e43fd87f325721fdc35586bb0d0e0e845e28ad70caa07545738cf303d22dd481b8fd5041131de8348aed18e7075456b4c6395c207545654bc598c607546454bbf97b6022461a877b0e8e442c5df81d5193a2f125edc0890766022461a8bdb2dc61d1c3fb85b918571dec58e4bdb98562f6c61a854f011232543bd8b1116562c74a1987050e122d345a487831415312638291bc97b71dec5ed859f162130ae1d9808897b730d432e96452342244492884a501121dec512cc0d1699280e3278a0093ff1ba4b2b45538f0a100437c855293833274044492b8f0a458a0d6c5f90359247e36e932c811302243bd8b548e7b2d9c4df89630a9e165c8c0873d0b39238e227847e91b71b1423f48d78f0a4a4a3fec33527e91d161d988808c631dec57f458f876647822a8c64b07f61cda299c1ff2b95022604485330c6230d43bd87452d2e340407fcaed074e2aa2044c089186a1e043e58c950bf21dec3b28aff0da2197437e95eb088645e45a6897301fe26fc49c912921ca08dc54640898112166c3a692bd0c6114ce3188089186a32543bd874d0a6615442cd8b490c9e46744b98971137e243c93c90dd257a2bca2a8c533186a1dec1d08745163a15142a84533986a1dec2c785330e8b2b5c0c983a92251163e29986310112166c61a8c950ef61d343a383a116925ae40f192bd2d3e519c2c74551986a32543bd87650e8e2d242a896b88a6702242cd8c35192a1dec5a4864f0f021d943a687470a651a5e624819318e518c604486310b5a19763bd8b108c631dec595455183c615422a9c64f0c6115463278ca68a6b1dec63b453391b646741fd89710a6a243c954426984da034c13444cfa90e) (ReplayFast.packedGroup 6 0x1b44a06411397d2037c19881131b3a05f46d684f91afd044e198811317d205f46f0411386622fa406f811302f2360c27c8dd682270cc45f4805501be0f8c3ae875f0c02181c089841509ee360c6b480f3019e03346e88dc726ce33648dd8dc3235a37146e5831b02364e14a3944f78eba1d7c0898411066200cc02a86bd0c02181c0af90e30b1a1f0c06780cd09ee17ac21d85670a0a234c9b38cd9237624dc6c98e350a0637ba49bc0df07c6180c69582b70ef6462c0258d8709f2037a469c0df1c2613e46c447c381be10546b284f91aed104606f84111b2213e473144f78eba1af42c680df07c61ab423f8ab31cb1104606f841109e6364a20ac0330c0e1814958441189ee037a198cd6101a60cc42088e1101be13cc7094411882a336419888d3082235840648be9018e1d4c301874b22821f0c8e2893713d627146d58db31b4636844ec49eb8ea61d2c3e189eb1b9127168a091c50ea633643a587c311a610444e28e310c02180c62d8c5f189e37ac5c249eb8c06374c6ee8e3f13b31ebc62f49c5a45e45048e2875319b21d2c3e188d30822180c7188c5f189e38042878a291a4a35ca49bd141238a365c49b8db70682382a49bd141238a0f0451b48d38ea61d7469f853a882b350c6b043319ac2035472f84151ac2034c06480c7087624dc0af83311ade011426894ed11a6004406048d38d6a1ab463b872c866324dc20a8d610192447c4ec8cd9228247146d0833111a635e46b9862f1ad90cc68e2875f0c0200dc01a8331138a37ac7128d8513a927163af8331006a00dc7038e4d1c5a0d044e249d999b210ec3af86010c0646ec8a089ed11a600dc01a8a43066227ac4ec8e4d01be0f8c3058de51c460d046cf48d3808a057c21d920911a64ec24f6d14101be18043018d671af235b46b8834113da31644f5860b241208a46b5493797d2378220acd6101a6032406a8be901be0f8c35e86ad0c0610546a08d430bd610442f28d9d1ad2371c6e78dd71bb2336449b851108ca38fc2438c9e9a87035472f4d419cbe1d4c3ae85e5223e14fa20acd6101aa1d4c3ae84150a76447c72f44159ac2034c0648be9082a35046a38d4301be180c6e98d751c2217a466c89371452398c7008465193d351e06f83e31a8b1af435684869a87037c2798e729a83358406a8e5701be13cc72c4d3f885e449a20ac6030c0a1052692c045006a037c1f187530d7a1d742f4946f0cca10ec6df4be980b2037c06880cb1a4a35ec9e08d3f19b224dc6af8d49223e354c1e8862f1a9e350caaa8d4501f22fa46a08407118a453a6a0d11f1aa61414288850f1ab6355c2f2843b02ba159a5f4cd7b01a2353c6a193c1019634fc69289371a9233646af911f1aa618bc3af86030e9635049178d4d065e45046a3831906822fa26a7c0d11af634949e08cd91abe032c69f89371a92447c6a9862f1aa201146ff8d4e9aa3037c3008603006e437c5214d4f9af6034469280cb1a7e24dc6a493c119b2357c88f8d530c5e1afc3af86031a8a353c1cb8ae706fe35441579254a1bf182c6a34d7b8196437c6bd51bba2824712281c31b0a0537ae06f83e31bd618bc6f2511f8c061814a9550df8116474c6924cd9887a33627eac3d1080507ae0f581269a4b34949be92109cef106c9e14e5588362052721c41f102938861578e169bf3213c0c840df9c8655c406f4a598c02181c6fc936714b137f607092629b7f14ec2df4d818c02180c32a86531489352e02392ac92471dbc49140df9c86180430294e51c86360406f4d2581ae03446a540df81be062c2fb80df223e1ad43568d249817302c7254d25a4662cd43958d251cf536f6b078d8e9b4b123c42a4b859cce51a47284a379bf647ec71043f3861e516206fc3f31bc2390cab88e43170a28dc6bd8da50342037c062926b0ea6475c88585c29b4b068435686b50e5648cc73d8da5257d28de6c08e4291a701148f743f387e6390c86f84350c06453472a848f1cbd209636595e88967396c2478e508963050428143f78b4e59aa1f9ce430c0612c41f9914d1b9d0fce72186010c0a0fdc21a8a3707e611646fe88271aa50fde7218b851b7e18043018dfd1ca2234c1fb845902f2438c6de8ce719d610a4067864d104a12ca724c821014136fe301914d1c8d12c672184b11cbe360621a90de99bf15cc288938299b318043018729246d12c62588de0970b180430294e4896312c45c28e429817398c2878dac970b127446986bd0ebe1d2c871817d1c6a364c1fb92b3065a180430381df181637ba258c49d1c8612c46f088d302f205f46c08b8521bd302e18d8c10970b10dc27a8dbe91a71af430086ad0c0a3f52258c4b10bae1d7435e81610b1a180430388d319b2337ca3291bb170a302c0ef81bf2ae237b2469c59109610fde300860507ed12c63008605096211641fb44b18836033c25888d323e6527a6fec6032299209641288d2946f180430284351bf921f643e8a369b4b397c73b85d11cd528a65148e490a1214346d24e499c9214446d552e782ae4d02971c8392d654b462ca8b2aa5871d4c3ae8047009614ea95bc6bd0d5a1d2c95b4d2b9a56164468c52bf9a4a2cd295bc17d090e1f6415b52b1808a4c4a693c14301f2349a61dc83918754abe5a38b1b08022c3a692c6010c063492956c10123154aa6080948aa527173cab744118c06))) (q (q (ReplayFast.packedGroup 6 0x2c2a879c115065943b611196168ce70b144f64091812202ca0fcc1f90ce659ca874c43d09a5437e2cf85a116253adeac6824305fe4c8437181d72b8d1ede3b394250f6d3ad616295b087df03bc4eb83ef09a13a8e05895d5256537161a08d269b3700ac0188eb71d461ebc75a4a49833a066463b4a338f3215649144a158f2a1f024fdc0e90999277e21a84cc936b187c2f7446d805600c42ca84450d9a11b486f45af8dee10042d78d9a932f039c17648df932e237c4cf497d820a569a29ac3a90a69237e88388df230e285246fd107221229244be802d1b8a28cc4d796f713be26d472996bf13f6480446f90e89b8b4424524802b005e3712874c2f31245437e26c960aa1b30c8c881826ca14703e40b35005868258326a5c8331ad1233618b93c48df31e3c20086f90b52111c26f88cd093100460088d4a99e7004467946658022199267fc01119fd31de0088c76938300444e047f380221fca39ac0110e6924160088904870b00441c24ffb80224f227eec0112df9338e0088ce2861300441844fd58022564a7dec0112c6d3ea600895ae9e5700448864f238022565251fc011147d398e00891e29caf0044a284e5580224792729c0112545026e008809a9c9b00449cf4e35802248f2718c01124c938ae008923e9c4b004491c4e2380224752667c011199d335e0088cd69c2700449044e11802243626ffc01123dd37ae00891ca9bcb00448c94dd980224462014c011005101f6008807c9ba70044044943f02ee4bac3ab93070f7e057c0ce89a518ed14d60f4853497173ac412e900e8a6b14d48c68b8a8eef0ef43bb4dcf802210ec8ef4dcb828a049a6e4c07b08f252740e983f8992b172464a4a178eda285a6afc0431abd1df63e6877c9b8f0344949438b8b920e2a2a9c7670aa52eee3788bba92471b4c49148c38086230a281c03d0a0510563cf841493db08dc4f643f78fc60fda32ec6b90cb914063b6850097471b445d14dc58da2394a6bfc39b1afd370e36895b89ad305046b44dbf81ea4f626dec4191fa936de17f832a91a70aac4694c5b8b76316a376c2fd0dd936ae04496549b47022496c4da181124b126cfc089265d367604494829b2f02249f1477f81121dfa6cac03f1f113646044939294bf022452f4d89803e4caa489c7831225295e3708a56863f1b6c18f4d878d725baa6c2c7cd22d1360e3779176865b02241964d7f8ede46fa6bdc6b12d0d35de3e696209aeb1b5cab54d738ed6500a6b8c7a5239d35be1ea94e29adb004421f822d241135aea5185d52c1d35a6079811a9acf51e49c54d65811252326afc0d91ca9259e0b989669abb012c02384e10f3214ea6adc151029e1ed26abc5d71fb9354e5438a7d080229fa6a8c93f281e2d9a1a7c34f0ec50cbe044832e9a9f14849724b1ba3e24a3a4dbc2f9166a150c58d40398db626dc8cd86030186393ca218039054644bca254d4d8ce638aa6a4c25f24f1025691880c50182134426580950e0e54ca63dc3f72cd6167c5964c4f8a225332461c41f12a5100e0658dbc801320ac46180bb0012100a59cc14b06320dca58ac1a928e6193c0f74acd81a2036476049e1ad5a17024eec07500e61a3a4eac35b26620d7a4e7c5af1629271e2108429213d27163c28547285526ee3798921119e128c95549ab84260d041bb94c702590cae044832a93432ce456683a515c5254e01793508ee70be466a854318f51b9e0a3812883bb09f414181b303b91b7e008910d256519c6008807d045a1efa037c01101361efa036c6d70cf25562035c35f12a60d82034c33d1be100e636d8703097a00de338872a806b1aac35d828480673c3484d8297206d00464d08035006e0ca403480392872004403687730fb21b9c17689c7137626ac4ee8032807300d401b8329138e313c36f806b007201bc4ea89cf13c215bc2a789c52145271e01b8d49138e43b48074d49806a271c7a34d438f420ecc3fa4033806600dc5064631847218c2599c76f264d25464a8915d2c89286e36c87050e59285e2ca941893bb277416289aa941b3fd475082652081271e4e38035006e27f618a83171e5d271e01a803720020c6c79e49c587d2271a4dbc70316650f2e16f83b10795004600889a0935b25cc490846a872302243df4011a20e0042009c6f10e2d00464db89fd1a8627144d686e50722283401a8033002600440ba8186936f27f46a18033006e286c4db823f0dd20b4c14049fd93fa2682506c6e5006600e4227848693fb350c4fe86df230e28321c8c249075a0e424fec9fd1b2a271e8c389c693fb313c0df89fd00d600d401b806f0ade0be47959009062e3fea4feca172be227840df95f113c235241cd89fd249e1d3c95a4d49806a00dc01c90051e4613e48054d47875a49f43a787dc9a8701ac01a803900de313c66a856f0b2e59da627c0350066313a6a0c03f24e534fe87490f3177d34ae2d096d09a4b169c5df4c9f8bf2483a62fcfa906363ef262dc79f26e53166200915e989f06840c44a43846e48922cec76d0b3928de207853e94531b440df95b893db2d8c1cd8d5c93d71e9c04482fd098127661f490ea8dbf1de436f49c5847e1b9ca2f49378092011436286b90581234e07096908fef038417647c3805600f492041f7a29a07dc94f4503819e53ea27bc22507820d6a20ac3b30fed095e12b880c8663) (ReplayFast.packedGroup 6 0x3b8476f493398be24ca788c1491e214cae0a196ab03193b8606d8ee0a64f450c90294c4a64b1084a164ed582de00a201ec041007a3b527d5c049044a01f262fcc5f062e0c647d5493392663c6c18a8f18a603411c282929ea57f03540648f02a327088495f4fb581aa03647484eed81b23bb27acc14b029205047ac4faf9f5e3ed2416c045232502f6416883323e6208498080bca64706742684bc195562f021bac34106e94c8699090c7083e42ba990c429083642e2989c19d034234e2982c22906514c06251950495e312ac2528af0a5f31e6c1c852d582862f3a788c14f02863c4206ec04501ba01f27dcd2d51c2d3bb60658f029dbf3ee476f8eeca5eb066c0cf807ca5470d04a4446eb879a057c95146158c2a1baa770c0cd1dc14b7e37580909daf00f476b52db803a02ca96cc0f302554b1601894f29927324c05d4e438086390a960c10902714afe215945ca56303a426952ad8a5e04f287bcd9702691b063ba90f6857f1b0416f82bea557057ca6b52a3833a01f263dc5a10b4e1a5c66e43f78b920fdc63d8b12869f5164044834ea527022419287629f8b09d4ae44211a03e084481c4faf842a08847d74fb59f6a084c7e2527d8362452a7fbc31706363fda93cc317073949ce9d180b2a4cb05644e05263844258a292dc42f0c81492e1559247844a080a64ac4d91929490656383a9152d429e32a919c87870f0c4f640b9852202e21a7c51b069d26ae0a289aa9d833b048538ecb08be3ae2853c46108c6429a760d0a11d821194861523f9dde123c823523d97c6124c2468efe9e9f3b442478f4ea473086410e8ff497173e1c27c8f7e941b28349238b8a93cb08e44f252338d364c5a914d61b15cd23263ab87158e9e1efa045c04526ea022c6f283e1005113763668921119211a426e8714a42f022430187a527fd31363cb8c4ca2ff37948bf52118c021b8c363520f8b265412904d3010fcd47f60a3850f0aa933ce0228cf2880b0f4445a88bb275a1012668c0f9084e0be466851fb844200b40a593aaa3e300b49c851ef8c3a54dc9b451e581d210d4a6c51e381de1ca48efc43d0999475e0d88639009210e430e91312e263794a5551d581e6453a8e7c9d70ab6026a8e5c15f0acd46fe569836b169546ee03b96e6965f150c5fd85a521ad06e60dc820695072adc5718a83233a2cba8d6c5dd1f3d464e070807ca31b3f1c83985dd20dd462e30e9406a2ef011c024835aa2d324442f0515d85e21e3498b51418092089c03e493f8b3624fa85bd0d71a610fde2e483f6979708dcb7c46ef8dea1bcc3778bca97bf2f7c1bc50538eda1842160c2070581400e4a380129fff01d403d82ec9f4f3e4c7cf87131f4d3ab612e8eac9e7f17547c14e2795c62b6c2558ae89ae71acc35591fc9a6f2ab41d48a9095570e945554d15874e0e8c56c42bba8ae078416c82ba9a1f19348ce4cbda21232f25ebd19d0c961f121c5cbd707150fde1fb85a1160921f603d80770acd0e2e43e838b1a1d0ad615a92310d8d15f622285930af9322e2c7832a98bb400c82983191e7d311e18081da8e6b06940d18c4718ee15842f58734988f06940d18c770f892f6628b81da8c6b1bec31a46e5935e1b924b4c76919151b96372896915852df63b388bd0c2206f41954a6bac8e4942532cbb1216e2e024f8c36b0f0e1ed2372d1090dc9279637a880c8dcb441cb7b86e4922b136422283e916fa307447f89250ba2232c23448ff87d2496c5be46e58dca25a454746e5922a25a43728d151a6e461c65e89b902c243ec1d595bf0b2a317447f82f106d61e1c713877c93731f743ef874f26a51b964b481bf137205844f289f10fbe1b946e18cca93e326e40b089e513e25afc4b48b4e93e327c4528c3ab21f527c632a8b63123a1f340df85f912d21f7c37284d91ae6370c62349e58da65afc48a89691a3e348432a8b63117a26fc4a3896313ca55f462a49e5922a25a4b5f8d1f26863ad45ec49b992d22d4cb5f8969169e4d3c8d486d312d219545b188bd137e251c4b188ab1d6a2f0248ac96913ca0c3c0b98e532d2e441c88496bf122a019c03289b9242e29445328a6b13e21a440df865506d63ffa4f2c96902e6394c9aa89e4983f165c60f43998e1609241db82010732569404982c0801b00340f7512780f24b6a350c6cd09561a82432c86514a944861798c9ea23f05448e343f5828606321ecc43907b20fd288cc58d020e048a0f6c23f03d9443607a9120a207367c1958301040541ee07993d89ab7051c20e850f251d33460a3855519a21b9a69fc7810b421f92677c5a71a7d1a7e06c87b50f62356c960469b8d3e1a6cb624ceb81f205a266bc04903623c8a414c6010eea1d8a0f5c6e32ab102e61088bb9105202e4002800703d531860ae94d6979f0324b078bae8fd70e9c9ab46a384520caa2bcc78d0fd6240c2d087cb0b2213642bc869f0d461fb45e7896e92330eb43cb92b50e9e1efc1e383c50cee19d466b47eb8b4225d448c87ea97c31dd43df49198dfa16844ba8d31161a25d42d087eb18c233bcb5f89750b421bf448c8be098c333acb5f85a112ea1fec48c8c6099d716844ba919f19de5afc2d089750ff633ac83d910299df5afc2d0897525be1fac37e8cee989b19bc9254be197c241ec626510397c21faa3fdc6f70ff5437e0a994888e8b166c86f87450b3e)) (q (ReplayFast.packedGroup 6 0x4448f08f392af624ce5598f0921a6430c85a848f255e194c585471581621c5246dc43709011b8637082738a7a044604794a90fa61e5413985c90b6e179c2f285610ac6236c046937d12ca2cec0ba94bb004603c4088810f220e3b5c41495b31e1e365c4f19353015e57049e8827b03be083425a893326424b7a499c4b51e1e3b5c7e88f2112663c7c08d8833102a12a460849e38ac2158c0468175002e0f347118fa892cb09cc2f383af078d236e13986e18bce06222c2c0df285a4c9420c8e4684e709cc38891011a7113ae06580d11d0909ce3888273087e21f488091cb09d6443c4b244eb84e6023c3e98711087e159c4f191cb0dc20f1c3f885bf079a16147fc43dd8b06568a143c7950f761f4c9cc9147071a0ee49e883dd09d509ce13988db220221f414387110b7e4b3438ad3b3079909ce46d83b30fe2440443e8bc5221e1b84047808d0f2a1f4c9e093570b7e160c2c2816d0cca2c1c79c827304120f8401482410e2a06ea46dc287078d1b860c48287811e05e414392ab09010a1e0478179220e4aac9c9408f811e0a1c2db85e70bca36940ae92cf0fde1fc446d94e102ba1f4c388913500ea0d4494d856b26a610dc24080b1230e4ecc370877f15a225f49a490188dc31b84312931b03b2008cad35019a0a2423c80c93b92171236e46d937d0309236e46d856102ba2dd49988677199e02bc0c253318e6e103401283910245236e3888f39079a236c116818501ce02c49d948db8586529c3d488df0ac205742e4871117c2061407380b11f564ecc3df820d0e9e02246ce836111b60e5c4f692d31dae4c8477092df9dda50b2969cfc71ebe0d047db52cf850e179c1e34da5850e179c0c14d0f9dde41246d29046964b2a0455a8ae11646343c59244e7930626640f48984850f1c448808d390e2214f4887910110fa139c04780b105da1e541e6887d178a14f414387bf0e9a43d42df44e7811e139c2df50af8282052c7b94fa78a7a0574ad38567011210fc3df44e7a1ea1204b1f84e7086e4b3a76fcedf20a10a0e37482829dc3050c0a78f729dbf406c317904693631aac4d842819dbe3b820f6c1ed27ea0a02424c34306824192160cf7d1eca0cec7b9408f8e222124893853d226a01d42db85e7030606140ae937d0ad64a7421f84371c9a4e147d3906105da4eccae483bd0e1a007c04782c0a0c309d4b094fa795664e7a726c9af2dee4b6c09148498fa61c443ca9107109216dc2f385e50ac2158c0c181851c9a4e147d380e700ca0b8c1e386711c3e1fc43ba92de9c9b1e543dd83cd078e19c407387f1002a39349694fa7a21e441c388938501ce0bb466782751baa23241954b07a0c24782424d1011092443c43e8fa71ec603142b8871109a62c1c7f08f9f1f063c0c776814301f202148e4818c9ec71c4488084d3220e0adc99848498e224404269887d220e443c8e5929d1f4e42bc104884907822c1c7b14849a21e472c94e887d1f4e10fc880815f13824aac38884d3277a15c40628848a15f0ecc4ea4fa78f2a522c972802302160ecc9c84849809a3e9c58390491f0642bc78190a101f2021401883d102d2212442588011056069c5c6820520614f0621b8be107f14ef68e59107087e4d92969c0e71f5619c496987bf00ca012c24453b984b6354a9d9c3b505d94eb615791328ce3039c338539f95a2434a9c9cec115fd27561de89d4a7231ddc1ae538b80ce018c2b65373a6e63cca9c2cab326c54dee2f393b2a24f10ec2f291270ad94dce7aa87131ea14cc699890c2a6e308748e35365856e4d8e861904d0e26434a9add04d1e6613e482244d38876134a8e4d1c902d14ac695890c2a6b319dc03e5117a22e3eea05cc14501714d5e04680b2a6a755c499c445189020084228951aa6a3176cb164f639ec62b5a9a4c105064a076c3b1802709d50cbe01f942c837344540dc832ea0c30ecc83053398d5a1af423f4c47865a311c19452e99caa0cb27b6c1012dfd2c1e5788f6d09462c1a05cc34101713b5e01f8ed69a77271c69d942ca58310dcad5513580f644d203ac07500e215aa8a8c43f0d1e44d603b856aa13b05649605061a53a1cdcaef840d004e080a7e5cfcb1445415e69c8482a04b558caef501d829e454216ac2251f560b548815007844a06e27fcc27104f21b1a7e6c6ad0d7e0a0a7a0c6b125d13ca635596a8996b19543298cb49e234a747944f0f9e223c3a79cc43108253ca63e995df0e6e44bc89a4f1d8366077a78dc6cb0ece5094a15427ba96652c40ba427384f609ca78ccabf15d60e6c5454d3b884a107c84e4c5f98be3c6478d83151e3934be6978f391e820c648034d2f9e720c5c18a8f28986730cc69d8d2e9ef3053ca5f4f399ff23ce418d90569eb3007c99c4ed780863b5a787cf591e1e051478d4f6d95e22bda5fcc71117fe12945fc4d3588ae2cee01095ce95a334d459f8653167527b65568ad1158a29dc567864d13d93c7e78f8fcd09f23f6a7b1cf6320c23de41a090249ec740747b6833b1ec5407619e834320394d1e19e8d269a6b195469a52d3ab923f149695339804605d2999c59316554cc659b84ab15fd236e35988da93ab1e844ea493382f624ca67dc0d9007e050ca7d8cfa807b00fc01e532f81b258b24e3c0d9031e214442988131abe271a992c03101b24c9276fc0d71dbd4cb603283089dc3) (q (ReplayFast.packedGroup 6 0x351606f846508be355269cc0df07c602c46a24d358b42164426c9232812b038c04a4d0f81d249ca686cf811f1618bc7b24cfd82ba599a675c43b2a691b5621f843b0e6509e621b827889b7037c21284191ca10e0e26d8383046e29ca170c4450da90b6e16d82e100f9339657483a71549331e36d867918ee130c057844c8f9316443e44911895e2442660c0f3083e350265cc5a1164d314633c954718ed11362268484946f190c51b49e398a2278c2528c9a996b0cf479e444d889a57d2659c0cb1a4d322e6638c8b1fc2173c8624c8b8b9a176c7f64c5795560ea454a4c518956278a149cd0d051e0a4c7744c2b87a210642034c1798ae4752608c5d5031d2f8e45f84068f93167c3e44bc7876a170a403c80716a12f16426884f107247d49c38128971703e48a74b7ba1c639cc33282b69673032c0c74b2581b235aa377c2fd0ddd2c5620e91fc95570e8c5554b0b8d9e3ad24e7c5ad139d2c1e10c8b389547050496c4a9b845647ba54cc44d2d4507ae34081ea911b1b4444641d783ae33f2353c7670d4d2a1e45e961e94ff085458a4a7d8f463fea4f6c6c51cc5278e67284a31965277e83a8f531f46443480b43f787ee59aa3f4c7e9166d259615b8e72928b1dd434087be926708ac0dd48dba576536c29f48c788764c8a438c08519d51fe610e8f788e6f176c92c4715887e1ee42b546f9a7d21842377d32d2549041665a81048dc7064c62846c1a2f646140094629829e050c7b8458b96f60b145e3420ba7ea082c180832a88e70e341df4457845207821eecf431e760c5479641eb83a607aa143c02d23f109c636586cf1509078662381e0820b330465c408f811e09c4082853d02ba5c541ee8105811e4c543888271050e18a495c926924ce1aac0bd83af07662e9c0be82c30d720e842a0858b020a02243ba95a7004a56cc23980b12b6e12749168b2513da115c37c82330d9e2d24b3c8d83088e2c22239c711011e09c4143862924ce05f40bd86b90b160ee42f98f62822304448554105a5724c5493386ab01ce1ad43ca87d3020a1efc7d384730be611e44ef4629850e023c93386bb24d21e54138815d25721c4431481850206048c7d380890ac217cc3df83b9246e54fc4d8861d129118a61e09314850f09c4143861582fa0f32143c3cd04e205dc04792670d721c442c582870c7a06849de447b941a37a2239c0e7087e1eec1169237276609d431442718d8209c439b8615011e1c4437187f90be611cc23d80b10e2a1bba3fcc6c10a791c5693082a52a4d1bbe8dd97148dc7023c39b86c10c2a1c441dc87f88d83023c95c87110dc610ec39b897f04e20ee423c849d0f2a499c35592690dde4c541d080e70586150438a8161075e0ecc05882ed2a7e4c143df86c1118e27b422b86f90d9e1c6c4a28943114221c45e5922888af115c54c46f994fe2a1c53e86f915011fe62f9853c8e6f18541e647158c2a060a371d1071622023c13892b91e721e547dc86e08c2b023c30a83c1262a0f7230ac3dd04e2023c38892670c2a1aac35c86e303424aac23f46e384e2023c93387110c2a06840bc86b90b164ef2370d23d18562f8a30ac43b0bd64eea2c2c0cf01b63bba25ac3af0ff1115e54e8aa30df22a6a138c18904e20f760d0853c877310ec684435181a6035482443258432084c7f842718e22023c9338271050e062216ad5b327362f82143c6b90d560a1c88092ab20ad0a1e2f593b484e3023c98a827105030f040c44271831209c421f81a1239509c6047863d220e499c35c87950f7e1d340d0858726c9080e0a4814f1e79044624b8f00811f023c088817b040604440ae82710ad6557c46d42718406023c088810302ba048c1388c610ace09e621d848084e31e542db85e50ac212042289353125236840ba42038222023c081815d0246080c2b5843f253a26bc29e807524d616dc1a88711224e24ca101c08f022205ec13886070222023c081815d02461e5410186010ebe022464587be84e3044404787d30f2a09e414085e50b6e080c3f8810302ba048c04491070e221efc143832b0ec209c430a9392850f0224081832504561d8c9a483df07ba185c91342038e22080c70f8fcc8407023c13c81110e221f4c3ca82810ac216dc3f8810302ba048c04487bf050e305c1ee8b3b0dc61d8ca5d820304fa0b543249236850f1e5404487bf050e3adc9f98db68503040c7d342798222023c0bb83c684e740c41a0906e84e31d8c1c68c1684070c94115939682231b849be87110222080c21f937b0dc244d403a915123c21c543888203022245443ce870923c244d499d853d0b6e01d404786e1011a1f4c9ab827304e2484422b865d1a6a009c1dc914a84e7080c088843f26f60f32101c1110e2209cc2f38279226a01d410193b3078d080e04782790406116413985e50bce1724a54911705024d8c9b9802d0292063c27c884f105e12d439b929f1716420c83d9066896b063c429804d1e724c8440a8d0f043e0b2c6a990b884f3080c05886e08407023c370808d0222080c03a80b284071b84b7b82730bca16dc9c2827104f2080c7888f3884071b84047808d295209cc2db85e70bca0444b7b93851f8a1f4c4b287f113c6593c25a877f04f2013489a87ef0b920ebc1da83b31eb2305c1018f0f022629642c28de093c709c490892c120c1259613985e50b6e) (ReplayFast.packedGroup 6 0x37c1f1875d09f236640ae955f0a7e1dec0084a478876037c523846513f63582523c4d1020a2e424e8c9d10d7d041626886030c02041465b9201197d1afe35f86b50d5a1cac2688a4717211afe4e684d1232a1afa529c45f0971291e26886010c0630ca4e6c0df139a39ca517d2c309a21a3402580470c02180c5178a4714a648045c24b7b81be00c46f08e7b1c16354c5f48d8b084a216492449db8d6a1ab439549d189a218043018f1f0d0d272e21d856e92cb0cac81f46bf89a21ad430086ad0c061cc434344d18d5a2e9c4d286bf22c6057c4b280ed087617ac3568ba70ea61d2c03787bf23ee13424b2c9cb0cca037c1f193390d5a25924e6c4f31cd5272e0d086be9393272411082151bf5272671682131c0d1f6e10c901c8d7f0f3430086070ebe1f6c19593670d7e387c60c917c8fb72dec8b180172b4e0f346c687530e961efc66c8b7b01be0f8c6f389cb0fb627444e69339139127361e687530e961efc66c84a11cbd1f6e5bd91631396180c4ed804b0ab21f6c4e64b7b879a1d4c3a587bf19b249a406f83e326722dea934c3cd0ea61d2c3df9163087e387c2b18dfe9b1705240a78d8a92cb2e9c4b24a2b9cde17647334a0981be180450483e9145539b67368e590baa375a933c22b065506ae35a86ad035533de0678cf696272c3c5898ac8a4c31b542b64a2d8c5e28b251dc42b2ab528e659a8a390c9e28ea346c06700ca1a3292cc7a71d2614ac89e4cf7891e33da392c71f0e4948f617484bca4670b0419e8ff6a45b0cf47c35229828a053c7af4d559aaa2d52589cadd03262c4a913d489029e054c7f350bd85d61aec3598dff0cf61cac21a96a6842342f410852118b864f6c2e2520581d60bb28fec35b28a608128fcc87b1f41212681488491ef947be84590890bae421a8eac02707e146e681d9096a35b29e45478a7703262a2a895d12b081d04ee09b813b0046042ca13516f96022bf48b4cadb03262b1a641cda11b4a0ea41d38ac48f6b1e04a0887b498ab315464150ef842a390a7fbc343203d07fe0ff863a9f9f13ac85d8e909e6f1e64a96853a9a471acc6914f13892e3c9a0dbc1b72c8118ee31d916e9df7052c0a28f1289270d64877914c8223044424684931df5366e6cd88de96cb109c2108fce96bb2d7c5b281d516b93c962af855d00f938d633a935897ff3fdc79283151e6d1c3e1208e348c6f18dc3874bf997fe17245fc931e83bb1ba40ee4c59837e1b4c136478f8f1e31625f8c4af22d12f9e5f881d517cd15462a8892a93e31dac4f84cf7883633da507ca0f12e1465e21f90c09e5b37fc1e246f98d961be2242c4bf0db61212690d53f0f890f0e853865507420f0a62acd2103aa315278dc975177d325e64b8193188134f632a8f1a927b17e449e4247848e3cb2619cc331a79344e71183cc8dc71b8c68951938802235a4acc7cf05e61dc44ac51618f0259d23dec7750f791fae0b087eaa2a31d5c3e051478caa2d8a893c45508a624dc0145121a1123ddc286908c93771b344dd51178e0e0b7ca6150ef8f2e1dd4a0042d78e0e0b5cacd47eb8fd643bc6fa40b9819a02e2864c6b10d721caa862c089065a1d5c3df50c18e9a1d543df47778f420ecc1e2835d044a1dda85ec213043a406a85dc4eb01923b927f5c085019e3fac43884a1292542e6016802b1d0d328e2a18ca280e301e40384ca38a9e328a6d0cda1154d21ee8d68f8c8cfb087443d467b8cfa19ec03e50b5836642ca855c4352575418621a95aaa0af020c0428e84a07f3f64560503ba12a175c84c50218f363a4a80cc79b0f821d3c1b0501785fa0cb2804c2af077d3bce81f8ef3052240827fdc0ef0e5243a27f9c6b30d761cba7f6cfc504ea007cab24ea58e423a927f5c0c910e251047934fe581ce3fe404841c9839206ea7ecca8d07362bb2788cf111f9a3f627f1c24318313f6e46c91969fb33c4459b4fd18caa297a7e6d10719a93ee69028f26990b1f143e087752809072e0e58d9e98531e6ca8c4b9f98522e7c1cd8c8480e301c42684ead84ea115a12dc25b20123ab481d4fa781960c5c683475181b2349a1afc7510eb60d7a752c72705ce398a74fd54b26513a0e06880cb1d053a0606880cb1d0137d61d391609a6310d424343ef87de13224d6c9ad1a6119763cb865c969f37d45a74ce599ca2d3a749c08927fd37d66fa8b4a9d173a9474583411d31096e12d8e9f04ca3fca12dc25f04b63a4a649c0cb19252f065e08a949f47054c8c94f6381d24d5a79dcfff219d3cb60fe82bc9e3f1ca41e64f118b8a391a780c78127ba1eca6aacd5516a1355e7398e6b0bb23782261c4c31aad3b5e3e79120965f12ac2cb8b2e99df165c2a78cee9d6b0bf4b01879b2d99330e0918e24993b32746614e479c8e3ad26abcd571e02174c2ea90ba9aaf3f8c7f485d11fb5130e76b8d56897b130c25e807c9e1f06cc11493189e0343042ee90c89d6b3fac86585d321a1327664e8fe70bae3f826abceb51aae3f92728c59715fd391e7238e509daf172c2e785cd1fb13ad62ec85db2179398e07480909a5334a499448fd888e23f4b874e519fda17648664c518d063142723c5cb0b9e3f9a663c683198d37d6574819315a536965a98aef03aa2b626d0ca9303aa2a526c1c59715f935ae35886b90e613556576819315ad354e06f83e31bea382c6f391b928e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc48ee4875875e262c1da83b3078226145ba8ca5125a21d40ea89bc925b075452a4875847207a437d8c7d10ea24b44d2899d221256044ca4ca5a20e2692640ca490f7d308e90e8a2a973732045cd839b1845325e8ef85f698fb0f1c1e683a11cc131ce3d3835c98d3011c9114c63811e4c2a35bc0890d6e4d1490c8dab0d0637fc3754be5ad7e2bec5798bf10a8a44243c58be512e2243ca158af897e3441c57e4be58c7e2fec1d097112dc515ee2a185910af5297e09e810b17c924d632a952105fe0e8452f863e91db13642d08bf08ea34dac8c045e18bf2195449a457b92062024476857b0bc2177c3a891c2977f15742af8f2c91f7166c0b088fb177d1f2625287c898a74fd488142938526410a2d5c78b1c0a16ac26f913688ef02243cc93070f7e157c63b447188ee11c43634c33819e123c0044c1f8fd243d40d54c0b8a1e14348354c058aae156c6ff4be9878e37f41e64bc197823454577405f8102017a581c74f06b9273e70a8c5d1d56300215cd529057254a44e785ab16052f96502832c971f1e3437f8b8e97c713146d1970d024237fa49ec70112792f3616b8bc3939a48c48f64bbd960a0f32272c1d515d1138e272842f2a5646c4271475f8de61bd43af4bab83aa2ab25d3c16b1da92e463c3933e971f0ea445b4b859a420f325bdcbe503aa30125a9cadb158e075457e4a7994f229dc0ea910715152ca632a8ba296332bb46398b50960b478c3e24539992e31a20fcc4e1098a1e9ca178539081e04c40fc42b9939e2c1215ad25505720ad2371c6e318f92c1e8b5918295b316b458840118022496238ec0110e391c960088724959700447f24a9d80224a4a52cc0112041293e0088ea4948f00445c74a4580223fe251cc0111cc528be0088e92945b00446874a2b802253021a7c011069d2866008917e9427004493942b580220ad2508c01123ad0246008809092fb00444be4a098022359a23ac01108e9281e0089712812b004404a49eb802227aa260c0110981276e0088baa93ab00448914099802202624e8c011234d2736008957e812f004404b49cb8022543a4e4c0112895245600893ca91ff00449e948c780224f42446c011272921fe00893a290cb004489c47f980223f7a363c0110d8d1d8e008876283f307e451f44418b5a110490d477b98c62ca23afcbc3179a07545de475d96a21d7458889030b5a3c6a3aed66d16211d4e34e8b4a8e971b6ca21469f92b61a7a35fc6b30d761caa35ecdb1160d1ad611c823314f119963328b548d5b2b2c1d48a9c8d3b347c629819318fd1a5e34b8ce08d372b0c5a9836b15b11a363a791508ccb2c4458e8aa915ae14d45a4405f8842017a305c5a524a5181e2a78c1e880b16442024605a52a5892301c09f217504160a28104848f1c2c12346018bca33aa26dc47120c109be13790b489a31db444644b382a22c6a208c411262d0aee78e82ba88231a7434d44058eda24521bac21d10fd086e06b87f88357394459b4113a3c22752082c21306e9037e212840480d71db447f403b84324432008c4d10022019c031803b0ade2732008c01101be057c01d84d11396041403589da820b041487186be820b004406f803b118d01ae00880df02be00ec03540df88221994739803b0022037c1f192b680d71344ab3405f88c20354a6a920b097100ee0d0801189a2037c1f186010c06181c02f80650092012c34680111c7e37745228dcd03b6519452d401180be1344346806300ca019c00880df07c6180435686030c0e00ec51c806b0bb2041469c93190ade1344346804b0092037c30086031bda38043058a44820b017c01d806b09a2180c00886011472165c3af406b80be004426889d1020a14149c5403b89a2017c346804b09b6011c089806300c2012401d80670022037c01883e30d7a39bc6d9806b028651bc52c942d0ade28aa082c4d10d1a012c26d80470226012401d80df006236b47018e4b1cde050c10a83d10c5e2f8c401405f8cca017c00886ad0e961f643f4405f9bae2fa4259801109a2037c1f1853d143a4bb4282860519aa1d4c03e89c10876392c72c8e6d00860f446528dad0286041499c805e820b010c06f8e6f084a00c42508dbd117e200c1108e2880bf037c73784251bae2fa41f186b50c021ab430381050e5e017c98c955d04a606ac6ac91651392288a02fc0df084a00c41f18e411bde0fac10d805e8ea7037c3028e6f084a00c43018607027e05740ac8d931c5236b407982211a820cd41a082071c0518162689166896700442688d5719a9004626887530eba004425986050bca1dea302c0df0c021d2c43284bf0c0a0fa48e88a4e90cb2744268868d0096012406f87530d6a28bc5038d8109e638044324a0781be13cc73349d1a5861344346804b0092011c3018e6f1c06392c6058a2c89671344008868d0d6a1ab439584b28ef72c645c3475f89a218043018a191426193c50846058096134434692c3141201243018a191426151470044b38022037c1f19339008e044c268868d0096012401d85c9006239cc03581051a8a117c52c8dd11b4e050c69d406b808a012c06f83e3267213443468e5b1af2117c2598a068023438c4e886bf139a39cc00886ad0d6a1cb421d8dff0ea61d7c301860702ba0564917806b238a2dea008c6bd0d5a180c3028a472256291c2f2875309a2) (ReplayFast.packedGroup 6 0x43a4824842701b22042038c22d207208ac7fa8227203606a4106807700e6070c0e28253061e0c649ba8f3300e23a8204ec5c92a6901c604f8a0d045a37548e6405d98163dba01ec071007a017418591a501620a0202ed1a5048625240e680b102d6048ca3f807909023f8c4bf403d80e2007c12193c702d61ba404e87f9234a474c4a481b1039a069c01382290162116412985c903425704a2c812328fe569c03c813f090212fc01e95ef0d161ea432e862b0a0a05bc02e80d11a51017602e8fc31f7e13cc7e0405d814a01747718f5d1f6654141a082132c46207a02ec55500ba016421180a71f623d6c40f83412c45029647b88f110ce47d405380a500ae3b745128ed282df1ea474d8ea913563a3201ec079007a103497f86ae807b04fc01e85c904a619146cd816f1d22066c0cb885107de0fb476495511d4d0fbe7458ec31d76521474c43ed89e63ae20cdce8301963a042798e7e82df180c05391f5109e065c7d78fca813b090c4a48071039a009c05886e90d7212ec35c92b3234a02c407787211b0d01c68d280b10dd205ac121937713da066c03896df05ca05bc01483ed090602743a6911b153102761f686e907de120a038d1a502d60b4cb6f80b104864ddc0cd8a1921fa0f040bf812300e24c441f68029226602720b5c30d02d64a0a0cdc9ed10f2090c4a491a5045202c436f819b136206141f68ba689130f8c41244858e5217da18fc559063e1f1223fc1311e6d0c7e18f86830d0a156405792f5177a17da18fc64b146615640578c691aba166c4c689911aa22652057cb1f063e11fc25f86db0ac6121447180af18a1121618f847f0d0a12140578cce890b121418f847f0d0a1a0c2b180dd0ab212fc2e3898f00961b82242c7950e0a27cc043826a863f11fc33c831e88ff11fcb8383c12e2111feb8384bf2192121436d847f0e561c1c624874b250e17dc2ac848900ca006c00c95b300da09d40ec92f91462270c5388a2714b614d44f74489ae0e12fc2fb85630ac237fa1f2c46329f10e0e02c818e84e744540d891592c4908f61bf90a2823b1c2c8a64099887e08f403e408785860f041da8875010e0b9c17282e3023a1e5488380991e4a1f043e2930b0eea192c5a6827313ae2aa45888b3715822d0437a84a5247646343658719062a251c45e905284e716e42f84099810e047488382e7169a0f041d983b5010e04743ca82e305ce1f4c04787c10f8a1dd413985f10fe217dc5828099087a1224897938107c909ce08e808f0f8a441c4eb8b11166e2c742528543217d05d664e8cd4823b0ebc1d980872dee2c6204cc7d322224fd415187090f3a21ec68491e324b502460ea8f18810f0e0c0488cd504e614f44db83b5075e0ecc38b80870782391c64e87ef01de54fc04c91bb1ffe4ecc88d8fab28aa42c42714091876a0ebc1d9838304e6024489a807505da0266b5f8b1881230ebc1d9838310ea0ed41e087d30be21fc42db85f701de15941748a3f0e4e12fc0488905030a047404c81748acb03bc7ff84cd230e2c621c1c27310ea0ed41e083830df6441c2b1808f0ac237fc5a6438384e61c5c0438875076a0ebc1e083a10aca21f48808383276515968838795170a1f043e2930b0eea192c81f923b15050e0e88382f705860bac1748c2d0bc240fc1c188a510da2d045468a43158109ce38b808710ea0ed41d983af078209cc17582e9282a5a242fe859b0aca441c2f08f25207e2e1491d8b368acb33543bd8da10f9e07542c884d9161e2a2c8f38447120206b459f9109163109ce38b8087076a0b0c1d082731262306c2dc92b90ac9138e0ea8b4684e70ed47ff91bb0e2e021c1d983af078225fc1399107221233542b784e3098659742cd877b230e07545a98b4b0d862cfa139c3b51ffe25fc8dd80870e2e0ecc1d783c10fa60b0c1d082730fe216ec2b285d5166e48ec81f930b163117562b785190a3a589430288c68acb1f3c5a68a8d15522c445958b49046e1b3c223967884e70ed47ff897f23761c5c04383b3075e0f043e982c3257246bc88984e30c6240fc04489db166e4b4c2b28f3f0baa09ca318c631210e42342ea8fc889c733542b784e2937b3ba41a08ed88c632a7c3188b3089c71e7c3f887090e0a138c26149899ffe34224c3d1b30e8e4742498d6892b8524b621a958f0991245648a85bc90f71ba443f828489c701c4271471787661c5cb5f8ad68e2f0ecc38b910715ad1c5e1d98087076a1c5c36487df15ad1c5e38b8ad722122b3a38bcad715aa2b4c54986550bf21f3c16182390dea1c5c4a18ac92d62461c563408787660ebc0438ac48bc330b43ca85e08df72e142fb46b58ab2023a043c087075e441c57645e181124c2c62387bf02ba31da1f2ca45140e27fa1a3c22518a5021e1e083b3010e28141a391872dee3ea21a3c3af15d9021e1d78aeb07820ebc1da86b515ce0ecc54a82c30f0e1bec576910915ca2ba437a808715be24b48c38ae315b62714a0f8346810f2ba48848ae50d9626244c38709257216e4b2e893115ba461c5718ae1034e3d642238a0b1c4e132456d87cd10f620942f083e51f06021c07c8b94926354e4b858409204924b68c396f71ffe46ec2b58d090bed1bee1d796bf15d91ad61da83af152a0ebc57586fb03d20ebc1e083a115da442457295811262202c63e86b5274a0b9c5578ae906d6)) (q (ReplayFast.packedGroup 6 0xc5c1a98895112e4f1480d88612606002c27a8a0d03de412c115938f1dbd038e0388f3301c6052c81c40e3a07201c4053904901c604fe21d84351749038e071904b00e205bc79940e382ae011c053904901da01f41068f9301c620d444e80711e6600242b787a9027e0de2071c0711e6636fc82040a780e23ccc81c9041014e3e4c6df8835113a02949af80e30a42412c41b88f90a5e411c20e85050012052c94785d72099038e827804700e2055c79990392082029c7c98dbf106a22740528135004a0074974831700122adc2e6904c81830a5c54a40a782ae05e4750918300e23ccca8b8eef209a4104a83881f113240e4052c14b066a0c5c1e2837306a60842038d0391c3a05dc0808157078a50d4502913f02fa0d3c1a98ea12096406c10880410762067403880c51ddd01c60a9904d140a0cd47c98009019201c482480a5014e413c8a285730b962c82052c15300560fcca444071819200ac51a9506801300240d080a51f7500260388f670352412c0608f932952413c0d08fbb0b9241342f995551dde2ce4426890923e622fc42980cb021205649a0938f0a0a411c24b8009298a36f42d8841f1d4241142b8905108f22acca5c87de818306a482580711ece062c2e481a11f76038c0b58eef02c23874060416b81963ee459c40e3a09a06a4825818b0bca413c2b9816103423eec0388f670b9238740608eef010a2ce424b884d208e21149c780f102d103060ac80e326fa030400e90710b7a44fc0c0851b02d5062e0d08fbb0352412c82680711ece172482485f307ca1484750818b02b204dc9be8025297648fa0c5c1a11f7641348248737109a47cc2e483e51d420364793818a835305bc7998541039a01c47b3816f294e3cca0cdc43d228105be27a904c813b08847214071834201c2049c5050a1e411c94f83ee80ef05dc7994071a09a3eec03880930bca01dc825904502de0a041f64093833617da03bc071209a1794279904a80e33eec0a1803f209a172482785f10be6027403b8eef01c601c4822803109f23ccc0ae817b19e63a8410680d11b8e1194a16884f084a10648fa9051208e4ca45318a0c80e306a42e480710322305c799407180ee3bbc0498143209a05740bd8cf31d42083401580d11b8e214c0fb90470a22390c5e2807120a107de8a6950906b219b40fb4077828641340658077109a213c8f991f505ee3a840409505298a52b422c8497208a536c82342f7a09a050c03b884d107205ec799895726b61444a9d904683373eec0a1904d209217cc39b884f23ea20bc17b8f9303363bbca838ea102f63ccc82080f327b240e20cdc143209a1cdc42988d9109e241c06c85c903364df47508463178a12e4282808f0b8e15c42cc42f79f76050c82690490be6166c2e4816107ca14d475085770aea062c06c94cd28f61e4c28280f902861cdc42788b9109a21148f985411c363864a4f808508063c9c823851302ce1c0411c8431253e103447588e705ee41141e78939129e117c210860d07d514d67dd8143209a02748248737109a21142e48f9307ca3a84438818a813b3e4c07c8fbb209a17948278573013a3a846e38083239102768268f930bca413c2b98fbb0a6a0274a249633164e023c15c409d9f763e4c82685e5209e14d40748143013a02cc010807f2976337c823409d8b923eec7c9843b0bca413c4fd853501d2159404e8c4f208e270494f815d26b502767dd8e1d0196027477745658dba17948278f931f7617246a68f3926fa411c77780cb189d14d62e4850525c62e2a271c351010612ee231842da6fe028a0e6d04d0a0a412c2799045085a3d9c0e6904f0be217b429b81772a763e4c75084838ae6020c52e41cd885a3d9c825904d0a0a05bc82485f7084e07340bb90471f2603e4373883b107e47d46198eef29ba4df403f8ea106a25342216ce1d02020554a2c80892382281417e89ca839b413427a8f33039a0fbe2799044839b10b42f49049084e14bc7b38147007e012c28281771f2603e4373883902fa4bd4750820d277d05be2da85050bd23eec826816f1d4207341f6c4f51e6505be2f48fbb02a2172482680d102de063c7c9884f2aaa47d4777950508b24b448849658839b172470e817b26fa3e4c77780cb299a07347b34281886a41341408ea108f205ec94f90470a1e2bcc2ca92bb2b5659642c6910919e90a0682685d902a2386c70c809f01a205bc0c78f93109a213c428955523e620e48fa88f31dde41040408bcf2a0a53145ac80a10e0208cc22c845d04a6283494f8a9b208e414458a94910f561da407d80fd282505be82681510bb203440c784f3208a213441c84f51e6605bc7b380f9299a524498041cd940a04040aa94a70a5614c40e6416f940a529c3d3852b02dd073651781228387413427a904a835314142888d6f208d066e213841b0842412c82390450a3a4a7a0c5d37d1ddd05be70e8a0502d728bca2c413f862e4102053c423083a411482383d5271102960a79038813b385c91889cd26e901de2e78b3880e31164116903904563fd4113901b00f601c4822845f08ca4124750809d014a21646fc407188b201ec03b80710c120fe2052d37504a6410418a820e80ef01dc039806500f6217c1fc86810cf6029411680772e1a559a052c22d2072053c1158ff5005e089c80d8041041a01cc0c5904b192e) (ReplayFast.packedGroup 6 0x143600a8d7a89cf00547ea44e3802a3ef2267c0151e5512e600a8f22894f005451f440b802a550a201c01513d90fce00a8e5687df0054729409b802a026a1f6c01523990e0e00a8e3086cb00547154321802a388a13dc015199d039600a8e128173005470840a7802a37fa03ec0151bd5019e00a8de4805300540144065802a01f2031cf4920c6409c8028f7a80c32df44a3404b9222177a024d0d70fc9005e0bd969c802b005c00a4047a0460d0482f4017934a068400b4045810e54c200ac9a5002a01840339187099500ce0a280a6802b0fb400a899a802f018c0308017135e461cb7b8cc2802b263c022801500960fbc023803307e60d0c072403380c6019403080670066269c02383ef0092166c022801507da012c1d0919f12e624841c18145068202e44c2800906420ec41d583c105da26344c1929904a64b3405880b71b8a3a7c13d8e8e8067263c1f6803316ea012c022801507de0fcc1da83b309cd01264c7804b008a1b82019c99b08160e842018b7500920114032806706ca1a3c4cc803313390d961d0879506ca2dd44cc898f130a07a41f7440b8742100c4c189371ae62742201c4031306262c1d083a301c900ce329803288070e845ba804b00ca019c6b98cbb0e8e1e7c3ca868f0fb2298452d8a271462299c3299244808f011400a804b008e30547c043f3a12a123c84943ef808a00540258049205a123c81843edad7e26921ecc83910c24edc0954383a0de123c8364365860a48521acd6d10f021d421a8c6f30d250d3e3c886348223044461a4303830a5c240c442f7986e2d3214bc0e901650a060448e550ec5091637486c7048a1c3a125ca05030d0776966958f086a02c49d8897f14ae0772006c41f0c5e0034203423d86ae0d3ca534223922a149c97242118b76023a0fbcc231d6904ce3d391db0402435438593f90496102c53e830902660d920ecccd5220e2cda0e6c10925ad070e18d9220835318741ec8a9c80330c0c19640159de201240238ed9137a005400c81c303523b420e1c019002a012402389bd1dd2084c76c8145039a05f40bd8ee51db6133c5c540198032019418781c31dce07640fb82751dea0c5c30a8ed083ef073476883171de9073674280150092011c4de8ed9028a073477281771dea3b6c82b80f9025620ec8fa88471a9208f400483c11ded073600a8049008e26f476c84eb2655070e18a8ef4802b011c76c804b1dfe018c03385050a1e14447828f0b24ba00540238ed900963bfc2878f050a0a01244de8ee904260514031806703ee226c2b5801b8f520dda00ac0471db2012c77f850f1e0a14145c381c3039a0c3c023804900361ea43cd83611baa1d3c76887bf06320054773939b1df107360e181cd008e3b640258eff0a1e3c1428280491dd2070c0fb889b020a1ea45c341f780963bfc781841b0092011c4de897b1db21444785850f1e0a3ba41098145009a357c40a8ee50bce27a425389e6839b011c76c804b1dfe143c78285051e062e1c0258eff0836011c024835b1db23ba41098145009a1ea43cd810506c2226c17e8979039a205200acf03008e01241ad8ed900963bfc7748213028a01340188015020a226ca7d81cd9abe16141e08ee4802b00c40258eff1e06106c0238ed900920d844de8ee90426051400a801b009a3bd418a8ee722a61bbc95f858504ea3a120e1c04b1dfe011c76c850f1e0a019c03185050a22497478541a99ce22a8a053c21306823502049c31b1ad101de19690170eae0d1c95381b880e3010493f400980123ccc05381c28013029c82589f51f7601c47b3817d02ee3a848268f9301060024827850d0ae62972004c00913ea3eec049904902fa3a840bb8f93010641048268077014e412c0388f67035229743738571107647d4423823d208607349078eef178e49520e6c9f51f760024049904902ee01c47b3817d00ee029c82581a90dce210c47c80ed209a2c5c6ad9047223614a4b5f8c1e835327d47dd80ed00e23d9c00485050a1e411c217929f225e51ba049c9f51f7605dc7c9904d014e412c0388f670012175c0498cd0814f413481c81a9208227d47dd815f00e23d9c00480a71e660c5c9c684b0814f27d47dd8077207206a40388f67028a029c0048e1d02fa05dc7508f93010607342b98593209e4a042828129107647d490780a31dde02541a841cd801227d47dd817d1d4205dc7c98083035201c47b3814502be4e349c141a993ea3eec053843b086e01dc824904509f23ccc0be81771d423e4c2c884e281cb45dc4c240a7a07200244c980e52092029c75089f51f7603b421d904103523ccc0bb8f93010601c47b38145239633542829107270615c43f441a993ea3eec0af807d041a01c47b38009028215bc3d49039062e53bc83d40a793ea3eec0be80a681cb00244c989f51f76057c0388f67207241040d480e502fa3ccc18b960d200a2adc19a901b065202641969115044645543ab89c10c8106a60048ea108c65bbc57b418b82ee58aa053c0a726b506060ae94a7140a0404a2c913f0a3628ba0b7c843107223e44268383251d054e61d8956827f0d04071c14326dd029e00491e4814b0324a44407780e23d9c07c80f300ee3e4a038c0a7209203b40388f3302ae038c08481792306545c7508eef209a032409f9041066a3a84023807d041a40e41e2814b014a))) (q (q (ReplayFast.packedGroup 6 0x4e0c22c949487bf13cc84543d384ee185c2c74345883a108c84283d521050cfe06c8e768663145c195432788b22a6a18ec5951a31039611480e4863310ec2f591ca86274e6c0128a1085eb1e5c3d1856a851f5244462828e85df2f442b3428f8a1e30aa145c0cb1e250a1e11683ec835310e46cf81a9045618743cd94e88507281c28683de84e30364608426d844a039211ac4370b3255048c5822b004e06cc2d8828326d106be06c935082cb020c06a84ba800f00fc10c831923e235a44118833000e39220b1c7bf0f8208ac2b186050c6105363658fd08233175c68e411782c24d3a035c00f230e2d52007cb552dee003c561876f0bf21f3408b84d900d6288450f8b8118e21b4c0df82f3073608dc1388235244a09a4136821f02ca05340518119103e0c8c6bf8863110e220c0b189bf113e206430993fb07ce20040d78345051e0bba11ac39b05e606fc26c876f10d6221476b831d0f5a08d46654165846e0e6c17981bf0da613643b78813103e0594145826d10d621a44428ed7113e0c749fd87ad067e0a1a177c62d03e10a2e0a680a282cb08dc1cd82f3037e1b4c3b78d7f21b2059405142718cb6194432b8ccb198a33246268ccc829b0e6c041844b04e101ae26c8ac3088a1b441f48595029a0a2c0df89d9183a01ac492859b0a82232c234849d0bd90a2e5da811716ee003c2ca87cd0516441c5d9428b8da2192c32a864f03aa2ec45d68b6f0e064ea41458b5b1712127411c893c829b05345d089511711053636881bf029a10147e6411795862c043728117176a05360df86d1080a34b208bca8f1602068456181bf0b2a27646e1892502c2232c47284d0801f2c040078ac30ede17e43e6844509b211b41f48595174635445b3859d123a24948d088e52b7e14040418117029a1514284850b07a6206417982f5172a29bc8838a68829b1654561876f088a0cc424e800f09b216742a08d510b36053417782f8829b13646a885950b3a1dbc22283310956109c5b3892511ca0534251855511de24242d9400f801e2c0211ad1071999003e26c8ac30ede17e43e6844507d216543688ba31aa22d9c2ce8331123a249421385d123422394adf8501029a020c08b82351482003c47a884b251e142c8728166846b2b0c2ca84d90ede35442ce8445066212742a0859b0bd9003e06a802b11b2208425b80a10922123440683d3046a003a177c1a10bdd053626c859507d214040a684fa85171b64395427189b208dc1798d7f0712229445389bf120643ac27c857e84af441c8848257135e2cfc12b86e5220e461cb7b831305162e646a38bd5046632b41f485f9221209c43e58abf21d62474b588cdc8517442413886e50de20a2c372910715160bbc1198aa725ee46a455f816114510bbe22285f90f9636144068161123a4d544ec8abe8517461c5f8425786261b9488491872dee09c43788711064e153c32a8bbb04ae002421993e12b7a0bbc1d08af3256a0f1c920969318e5095e37283132212461cb7b82710a9e24d42fc83270de21f2c161858b051629cc5488a97228e1114594825712390a2e2fc86f10f960b1453d9203088a57dc14595e28b170eb41e2454f8dca0c9c8c391090f022be42ca844116110c9e18991091a8e0c9a219c7810f9619545439002864f29442c58b2286275afc19385c90dca1f2c8838b4b0c221e043b4854f164e136469a8c950b2212bc17788dd09fa0454189832d15790c9eb7b86e5220e33543ef91872d7e44243ee81a1135e1aac3598b4b0e8e1d3c87d89b9267a1e0495a83a102c22b4c31f8cab17a630846888b97237e0bc44ec96e9123a345c44583272e4610ca31fcafb2b7e240c4ba91611549018632a806127f9162e37286ad0b1518463088cb91a1518462d081d888674a5cb8586430866558c1e6458b8c7e25cc4df93e105861b2c3b386550c2206f48c791872bee162a329c64f0ca6321a3d5c3b52af51a7e4cb83cc80971d9c3c084d90b2223b48da84af0d3e012a19bc7690f1a1f2c69a8337192907ce5578193155907260f981c88f3b1d1c9484773871614f44db90cc8ea330c4b248c088e9709f49d381790b191cde37986f88e6b57440c2472199de2c22142d12d21da0a1238cc5910b2e2ff238bc2fd294e0cb2387c1d11b3d1bee2e482f9149a1d148da46ef8f4e28ba375c5c90ee501ee03d93b108991b8630f85f68a6b5ae41ad87a7294d00de38184c5006d073e21c8433090243540548687039e14d236fd70d0d87021cb8846b78b4a24ac9b591d88d27050c657812c8cf719ec614933702ae25341d592c7033a4d0c1e28fff1f5519ee99b8c2907560c141c992e70cf6175c3e2468f85d615da140d471265e1c6a00ac0150501091600a824483bb00540ee4133802a04ca04cc01501311a1600a8c80807b005401e4681802a1ada33dc015177d11de00a84768ce3005460241f9802a07e2336c01517c5197600a90bc8c8b005491e4641802a38d231ac0151e4918c600a8d128c5f005433d44bd802a12f216dc01505b5185600a8cc68c1b00543384605802a4bd2301c0150dd517f600a91ce8bc3005439a45d7802a29222eac015123116e600a8dce8b630054a4c4599802a35b2037c01500dd161600a8cfe8aef005463b4575802a1fca1c2c0150709159600a8a568a6b00547ee4529802a338a184c0150611) (ReplayFast.packedGroup 6 0x654074908f21060acc96240519f92423425b805103b102ee0278f770286063ca668bc51f3605ec75840519f920f940278f77211a050c0c7884d109e20e48fa80510a0a144484280bb28f6049c7cd800502f6422c2f98eb1295a35bc84140bb80a21414846804f1eee144484280f11f92050c1f2803f017650b4086c047211e088482f40f18062420c6b785f28177011c84784250852420c6b79086808f0cd40278f77223a011a028c04f1eee3f240a183e5031e214444c884f23ea213441c805102ba5334349914f1f3603c40018005001605ec84585f31d6252b421d8bc521061164aed81232156564418780bb0ad6417c18987a906f102ee22c94db210a593c88486092bb6009c427885910a2013c29f85590f460c7405d93ab038a423ca73900e81770cd410681e7040e408a028c5f1009e44848448fc9211a013c7bb8143089605bc84386e7171600147cd817b21163ac46e380d1109e2f1425991f508b2119421583450142420c84793691ff62832027c10d1f92013c84684b7017612440868fc9026e42240ac805119aa440443e856724ca10dc21d843f210a420c843908f008600c406c8271213a04e424b8f9b0046271c0b5821f042a3bd4820924b2045014609b908902b202ec248810d1f92046c21886190f52014419a879b09a24e043dd84bb20be420c843814f0436108442a904108c2183475844d1826e422408d80510c324be4a2c8f4709a20f5423d44d1817652ea08dc10d009e421408d85f281bb037421f908e84e304347e492f928b23d1c0a4818f04e2214208dc10d1f920f9424b811a8977056405d955f0f5204347e48e3b013623fc82f800902720cd410d411b826e422405d810d1f92063c428811b1eda4274268411b82b202ecaaf87a9021a3f2419a82710136046c82f4271a11e4be4a2c8f4723f6417a09bc10d009e15042f885410176335421c8f6d268a516205dc10d1f92013c84684b70175046e10d8008817707640868fc902363d1c0a4804f017617d42929085210e1724282841b092204347e4804f211a09c442a884d08b222fca8094cf21060f3caed411b8176013c08681370be902ee086804f0be2141471d85250aae42140c084d1021a3f2471d81811e8e05240ac83e50b9212440c79555031221344278ef501d222fc8f9882f017601946de80052106046c6e490f8892f04347e4814f20bd1246248810d0976013c2f844918922140427d804f211a149484284971dea4df4aaa81868a0313ec25d810d009e423484385f5091a149484244fb8976043402785f109220434a4d818289a304340c144bb821a3f24027908d03b212de2e7908a889703642254491821a3f24027908d1c7612442e981812111124671d94a7009e42342489087096e3bd424b90850a5a10ca25bc10d26fa55540c24491a94e14140868fc9009e423424e80d9091a421429290890bea112e0a88427163504360d0810d2112013c846908b0896172ca2c8a05268a3352234c17d1d6104360d081571c760434293851b08d20094085810108da3d1c23dd08309f2422a234c46925ad11b621b95b3105215ba234c10d009e42342348179135245141fb4469a1163ac409b810d0a4a4214282804f211a061c2348bdb0c7a421c2e688d488d304342929085009e42340ec95170b9a3bd48438497104e10ec22c93332d7e54f209bce3b030104360ab8137021a013c84692e725ca26a42c4838a809f013c23485e70a42522c6a7802302161ddc2e24469a112013c0ab94791c7610e4219d4a7140a1bbca2c42b3841a0884032843d211d013e7e4804f056610cc84442b3a55252a40c1404f809e42141598469253e529cb344469809e421415981592976009409b404fa0be11a4a548f9b25523d1c7e48149005a056402183e5009e063c87c884d10a247cc8fd94a5211e421c21f822b0836527c03293711dea038482044698566529c2254313a0be0864189443988723d1a189c313201d112e2258f4685670acc7a385210897422421cc4f5211510ce2ec908a856714c42958fc907ca0acc71d802f201e2a74a2c43e581a2032c6038eb08567417c29090890a5e421420e80430566447c7e442b382aa040471d821304420864811908f201e359450442919dea3f2482f8081013e002410e814f01ae06348de884f10a20a2414891f51132408c0508253141a515c9fa830f25090a9e033962e80d3045482f814f1c760c3c87c83e5210201a441c884d07ea450c06380d901ae032c758908720823bd413a808d05660a9c50943e58512053c1f290230682084c5dc885107ea035c06590411bfa3bd21f2c28928ae0aa412983e487db06c4a2b93f52296094c14483e586ea0022189d05f1c76084c10e822120464104189908e84db4a7c8424033828a00fc10c802f037a179c0bb817d1f363ac407c83630066203c81191f504da11ea1b1ce3b01aa032484380951de9085e017843707da3f24219803f08720d8c8438c6102ba17242b5908b0f52085c7cd81030246417c18787da842f050c01f802f07ca50b4758820d042e0194073904086c710dc1f68fc908663d1c0de8362887306f421b83ed1f9210cc2f28c611e8e0d8e82f90f906c6352a219c0d901a2032c8438eb11dea11e430043ed8bce472a1f3c505211a05dc7cd817d01f2422c8a291071d6215cc15b808302d2)) (q (ReplayFast.packedGroup 6 0x60c82f843b01da057c032908b0066013c7bb80251e8e03cc2b787a9220e01548119005068243e4a65822b211d01568a090c1183d00ce01981791d620154282804f1eee00947a380f3028218f422c8129107647d4a8295551de900ce02a8505004a3d1c7e4806900663ac423c847a80d30154282804f1eee00947a380f3028204a441c884d1f9210ec6788d011d61015618c8fc907ca014682f804f1eee00947a380f31a0a0fd487c8069109a20e46f8833506824fd48114033809e3ddc0128f4701e6453c41c884d1a0100960288105009e3ddc07c8055004a025484140258066421c0128051009e3ddc05d9089292209b205dc5eb18c102560288033210e00941ef809480ab00cc843802500a2015404ac31921110156845883b108e015477a80f1009e3ddc07c8033210e014471d843502fa3ac4041908b02d215cc84685e9012901560288055019211a202ac085009e3ddc0a3883f105620ec07c80510066421c076815b007e363c14480552082026c847947d201e08a40328435085e420c842803107a20a3c87787ff0c56408c0d3820480ab013c7bb814710560144019908701da056c5c690230336423c215821f0f8611a2019c033009e3ddc0868f9b01f20094028908b00aa179c0be8c611d62420c04194d5103621140ec859102d10156845804f1eee04347cd80f900a242342b9817d02ca3ac2019c0dd2112109c75880d52116118c24e91ef021a3e6ca5a881f11e6013c7bb9089028e01440d0928f09e6035c8414025804a420c01983df211100ce0129083006610c484283d1087e423c21d90870aba155c20b805102ee3e6c282804f1eee05f466a908b1d623b0404194d50b22207c7f588b511763bd420383eb24024d7416f86d4806701440bb8f9b004a420c0188505009e3ddc01f908b02fa3ac42328055211a179c05d836320be00cca5a8145201e207c40980e5043a002202ac08301f215cca4b40258a0a01440278f7701f605dc7cd80f9211600942e485eb0bce421c846811b0a46421424694fd1216243445a883d11b253fc09483cf00aa576c22c94ae8237014407d81771f3610dc84580250bce42342b9804f1eee17ac84380f911b605f422c8eb10106035421640259c76014407d8437211605dc0ad804f1eee33f4177910707ce05f428c811b004a0f5cad3858d01122a743df859904fa28349eb411b82fa10dcad995db05aa1dd44a2950312fa102c228801481f70144234804f01f64234844850500a23ddc0bb8f9b0906422a086c17700a104160bb8f9a81f70374758802b009e3ddc84481470a0a01440ad803f02ee3e6c07c80fb0b9215348f780ed086a01941b1820d100620e437340fb809e3ddc02881771f3603e406e8eb121121414373883b108647d447c80fb2dc6356c59a8493210903ee04185e9210e534c84540dd82fa014205dc4230832422428e908480a3013c7bb8fc900a2422405d8f9b01ba17241f294cd0a0a143c842908b253e03c6279908281bb3f2402880bb1f36422c0278f772112050c2ec84f32106035c0b78b8a81af42240278f770a0a143c13640bb80a242247e480bb211617640ec40bb9f920f942e480512112013c7bb81431c7238dc84585f72aaa3bd40c7884d109e214445f91f3107247d4479817b1d62541496a8081298a1164232846708ba1c040509083046610d4a6d83f1102e42141e783450a1e2c54a488693080e1da407e80fb25f9014606e9083086e014406b908b0bca421c7e483e50b9205740278f77028638ec05d8f9b299a063c28288510ad622643d4810501e21eec82f831312fa0c3c1bc40f19f92057406b80510bca421c84580dd2106041421b83e50b92013c7bb94cd0a0a15ac0a1818f10a600fc847842912a6403c16a90c1004a03c40914105886e0f942e4804f1eee5334282856b0f52050c01f871505ea423c46f8313035d02ee06e9083086e014406b85e5210e3f241f2815d009e3ddc0a1803f1c7605ec4948eb1060600ac18780bb0ad6417c18987a914b203c438a82f527de423c88a84292046204444e810481e310dc0ae856b0112013c7bb8e3b0f7e2a749c0900f210a106c10b40bb80a21794843908b02f63ac42318fc907ca172428280ba81bb3f2406b83e50b92013c7bb80dd0a0a53347cd817b01e1037602880d70bca421c845845f08423f241f285c902ba013c7bb814301e205ec7cd947b031e215467d884f10a6083445c88d9021a294c84283d1091e0fac77a865901b903c602880d70bca421c8458fc907ca172475881850842013c7bb8143031e33ec427885323ea2364a30950714a63bd4165926d2081035e82f80d7210e03c40ae804f1eee3f240a1803f0236159c6308431087e420c842908f0062088419f411b9f92035c84380d9211603c40278f770a0a53347cd817b1d62118c05d40d781e23354b71815d00a2013c7bb8fc9028638ec21d856705de141428c905f01ae569c0818f9b07ca533206bc15d061e022454e806f001248e406b8bde81e305747e4908b0bb6421c21d82ef00a2159c28c856f07ca417c078900f005e086408d8eb1030a0c0caaa808900de0a4208dc05102ba10ec2b3851d210a15bc282804f1eee3f240a1817b01d23e6c5c5883f1c861ce49dd8615211d03c682f8e3b087605740278f771f92050c01f8a9d2b4e25f41818025111a) (q (ReplayFast.packedGroup 6 0x24b42c394a92372339405d8af11a5d04160bc8104814b105c0bb802506ba0c1c05280e5020b06ac033c6e900ce34c495940e59ea60c5c83a40a5814a035e56180bb955e0e9c54840a5809a3d2c83290291d663bdc016814b04260292048c0250026015481f4077804a004c02a8177039a405c81f405582ae03ac1e0830b00aa4d3c9a1941b060a4b9c459835d044a3eacb4997050409004e1e080770342441c0098fcc80c73d2c832901100763e72009c0eb230e5bdc031910921f61f743ef96bf0d92004c0e692d725b6061a009c765004a02540f196930402004c04880bb01ae0e6c6448c8d2c9231c206bc751187102ee5d68a6512262ec2048cabf19220e6c5d9401385863c64343809115a21e04009873b128d02465a280911eaa434c27a8ca681232e0c329839b175101de0ab8101135e048a031d30500c5014606b8051066a0f040bb8a0501220c2c8d4924700ed024619a8051140a05dc0ad81a1078207640828091220e461c4d787df22de36946c186b10b26064c88c8ae081230f040288335140a041403b81770342024405d81fd01c9041684c922d20e903963f481ab242212e205dc335004a0f040288a0500ee0394112817d02ee056c0d08105068e48149fa80bb2131039617382df068e40fa06bc051078247840bb957b269a024206ac09b0b721f1205dd5d5009e446415b4091866a014450283c1004a01dc8889007222a0b4c4b24077a4662122031d109274a311a028c0e5066a0f0403b80511b460c2c02a802520ca42bc7be88490546491c15580f1072a3bdc80881791d665664064800680ab073406a40518176018c0cc838305b201dc072833501d60f04012906502960c5c0488051157e00647be805520f606e441a866b113a426c110837880a3419471e83350cfe1dd40288223086e270402a82730c4d024603b802500c60b6416980bb0122311c81f4091878244248838090818307545fb40bb80c606641c1807701ca0f0405d80d7086e424427c9098817701dc0d083c10b320be484b409188ae311c05d8abe80c702441e081a1066a01dc88491072dee3f348c38457065202ec5ae96bf08ae02ec07592051ffe5a4c79d822d25da0fe406080b3003a40ec96b806281830ca4acc89ce812301dc1e09065004a01dc0728335078202440858317155d024607283170296024403b833507820304086811b27ea491c8088023034e086496b8f7d20f620cc41a885d113a4f341bc82530326255208dc31702960cd48148055042607347ce8dbf106a227457a8378821b0cd48f09111205207a455d40c180ee0cd41e0810a812301dc07283350782024401280c102170d1c00c805481830c5c548409180ee0f048324077866a03ac1e0807701220434012811b039a4b5c00e810b017e0e4c80f8f951de20dfc060411b878201dc048810d023503ee3ca80fb1429046e7fb8f72820b0cd4082410d866a491c888830b23c2041662b8bc08123009416982d905120f04048832d188e1d5c2378cbb023644a2048c2d300ee039419a8091063640040789565203e008c1a192d71ee503ee2cc87be81230b4c1e080910fc6041453a830b235255940bc900104ca3aa2048c2d315860eec8878091155d01de07283c1067a03ec1698025062e043403b8da3061646a4ab2817914ea3d841328e8c80ef03ec0728025062e043416982df067a068403b9257221e442c3ab832d157e02445f98bf717de023c921407781f603940128317021a0b4c16c833d066a06844d08105065a0ca462381b508de046c03b875705b20cd41e082c1055a081c950819925361bac7c2407781f60b4c01280e5062e041416c8c4706520cb40da810d067a0cd41e082c1040e06641c184090cd601da08dc3a516a9043619a81cd26be00648d49257020b2abc1d28ac281f7039407d8317004903ee19d833d066a0f0407d8da3061634dc9238ac3269607347b240fb866a0f0408283a315564784548911101f5041619a83c1155e0d1c07dc0190581039607280fb06763cf2072cf3107823d2c19a80e5003203c4012833501ca073478b837f1e7a0f04151839506523cbc18a8aae81f70f047a540f1a7ea0b4ca2b40e587823d2c65a8f1481bb166404d85ec81b74b248e8920480ab01547be40d7a0ca425c3d7909a81ab0e4c18692d681772ffc62e40958e8e2c0a034c7470e9e5a4c1ae4019940a006496b4055868240a2028c67f0f89013e058827d1d4627fc21a8320808f40fc012c0332112009421c4033809e3ddc0128f47028200cc2e480511f920f94023818f109a213c41c882f1be235a41b3905e808f00cc0288fc907ca17240278f77004a3d1c0a08055008e421c2f2908d2116063c27c884d210620e44ab85050a2235bc8424047806601447e483e50b92013c7bb80251e8e050420d8429210a423c0c7884d1072255c6f88505008d015601980511f920f942e4804f1eee00947a38141005a0cba028c1a1006700947a38033086e11ea019c033210e013c7bb80251e8e03cc0a0805123961414094883f09620c3c0278f77004a3d1c0a0802d007e417c87c80e50012036c10e881529f610a48418235211d014601990871f92036402a80511f3501567e48033210e03640278f771a4e013c7bb8fc9004a3d1c84380d920be4d1c84083350682408c683830f07da43e2019c033004a) (ReplayFast.packedGroup 6 0x3354645815d0a3e14642e1921f0faa547c0b880152bb9017e33882e902ba16e417589c1014e10fc21b854124ea5afc05995dd00720224b53801105ce0bac9ab85f30b920b7c00c8711010e171c3ea963d0b060efc90b8b5116920414327805f020e2c42082c10519cd041e2008b1c80bf3af477e90ad00be427a082cec115e62be42a98afc81670574053927505d216e4175843f0d7e10dc16f82e7020a02cc00f801d02460224b1596a72166367c01c86df077d0416008818481f74bc41ce40ebadee44240488bed0f522dec6018c010caa2d840758bb716160b144a389430012243c4b58fff21ba5b2cab18af318123424863841517f103ae1d88038801f2cb40078b4281cb0b1c164881481b734948c2827e81af1e543de40d583460694008862f0e65031664e85f703b1001e00380c50e0e0f2c1d8956900321a04b5785d705761ccc3e282bf229233ca003c007220e2aa2062c0c307622f32003c67b2ad21e6c06480c3003202ec88387a9079a17842eb86850e6634743e288c921821b5400380c5207e468c67840c5983240fa003c6d50c0608341e691cb2e3e1ccc0ce83350512035c06286d50c060f34b8f8d1d0e6600e419a800702f205f406a833306c252941fb8ef281ab035415b921107ee3e648068f450076416a003c199033a306406d80071b3a51ba003c1871eb22cec0ef846d045e51b41a982b7207a3d0c82c8eaf1eea402c0a5825d000d035e282858d0b0e05dca268179294a53c431e845901ae036e06d80cd1d39036e77580d31cf9035e85c80d71e6a3da482e90550282330206bcefb06ee225444b8f77107247d4551812b270e3a1a06ad00b1e86416401d8f9681931a0400c83cd0072374c05d8289077e0bfc08c8396817702e42eb87050032257405c80190e6618f43e240b9879a006600c808722d901ee07988cc80ef05cc2e2852880e306a480b40698f9e2792006c21500190176092805c80cf1d6412240638da21012023c241039100e602883c480531f3469a4021937a3bc200cc019002200a403382eb05d20c0c031890505ce00842e2803908ae188423c80688073004417582e9008e008400c802900ce0c0c0318183078e0b7c1df89050b8a0e3c23982e70072030c0dd8403139201a664581d880c70bac173815d2b4e018c96d406780220f1c17582e90052011c010801905be0b9c883808900ce3db40ae8c61014e1a3c06a89c100c618843df86bf21924fbcaae818517d20efc2e2896707160adc7f486291e0e3b1c088932680cf311c33c90c480c71b6c17480a701aa10dcadb8a4a8073491c888801f007202ca02ac42500e100a600882eb05d200843e28729193a0762010c27b090a1f1200cc011078e0bac17486350f8a1ca418f80110032011c18f958b0042009e0b985c28043011c17582e90c6a1f142bb952d0042562c097868d0f320c7c1cb93c70d8a093c2e1802907c24b2c642402185d20bac31a87c501860b7ca8e868305ce0c7c20792350042009c3928251071e02e42e1404785ce19ec175805505ce441c0234055aad21e6c061808908ee07da028c011078d006626181d8802300443e9819900aa1e844d4806700d228aca3c86ef00d2516400883c100ce1f4c0cc80550f4201a45159661077a30346a186ab003200940d080eb00c601446c380b1240901460d08025002201546068d4307820ef4355801900ce1f4c0cc87a100d228acb30806301f633549708051041a0b8c114822d1736188c03d81790b22277a034c05500220f0427b811280cf0f0402a8011077a30346a186ab00321aec3d0819923c200940d080890f3a025411290ed2d260a1409d894902fa5984031c2b7099203945fc90c280335bdc03487d880272db461f839b17d5004603b801100aa13dc1e080130f3a009400c82d30fba40fa00cc067003201dc008805509ee0f04009879d004a014406d903f0176018c00980ff16a902ee13a818680cf006403b801100aa13dc075819900ca0f04009835b0f3a00940d081790fba40fc16980bb0fd206ac0b6804f0362019a00cc07703320f04008805509ee004c1ad835f0f3a00943ee8123020e00649fb40778782004402a879d0342405c89e942127be05dc3aa857513c21dca02ac055012226bc03b4091ad0a095a03bc05500ee00940288aad158a0e6c53c4077adee01560288ad680330b4c81f401386164d0c8fe401182ae03ac1e0801100aa00646cb8d9f202e50d4114853500ca004c176970521d9004e0ab80eb00aa00646cf822900ca105c0d08d97286a27ac1e090170a6a05f4187801100260144155804d00ee553c15b8ecb20ea39d48698f09005608840c080c921be432a03bc3c100aa006480b853505be367c008913102ae03ac11480650342365ca1a89eb0026026c33f81cf056e170c08240558122004603b801300aa01441e082d3002228140c3827518ce018a008c1570642068400983c101ae365c6cf81cb286a09d403389eb056e39d4008810587ee434206bc2d3002601545aa80ff004a0f048328ac1062e51647a540a58c6a2f7203bc1a102ae0094009805500a20f040bb81cd202e01dc16982e7064202ec05281d88177426407280d6814b055c0e688b30212545c0bc80a5017604140338976820b09040d8944f12ed02ee0bc810925ce05dc082824103623d64a2795d509c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7e680490fc6441cb7b910900c6493c3a6874f01822a145918ae515724c7427780950742166c550835915a235c42e240c18f0224eca15859b12c64af44df8ab5228e2a02031d6f715622b6c53d806315f101867e6800f022244240304049818202440248111001e45a4088800f03e61f8c883924f2dee5afc3bc91ad169e036c0c98063159d036e562957715c90306088800f01225b8c3f1910719de2c4a030c78105f2246c390404981220444b71943f01b601240308111001e064c6778c4a80c3012406d8111001e064c3c09109159e0be448d404981b6003c0448111018244243ec86b10d920124303859b0b4a12e42c3830109c2018463c40498182036caf8800f287e04443c089b305f2165c02440c181b6003ca1f87e30222030461e869d0b421e0419b967a8183036caf8943f01d6165c06040eb801e1bc408887811791036eaf8943f01d631bc00791070222442463680db0a7103aeaf8800f287e04440c98c4522122b3c06d8c408183044400787e3220e1d4c63584ab018225cc63d96d081831b3400786f10fc60444883892108d6195437184dd08861a5a024ce2700921bc463a406b85f216440354095801e1bfc0888781074e08e48bc896f0fc222840b0925e80d71dac3c087cb0b42136469f8a0f0e7e1d042084063846e1954179839b228e04bc491892702c204544378187013e3162007c0630dca2bbc03189af2212025422c800f00d608dc3e78063135e442404a80c10d9a04443ef87dd0d621d342c6816101d630c460995f708861bcc48e85f9101903ae11b82f3073604bc1c48ce9114a110c379811280d75bdc03186e5135e44240888769018202548838b7716d22a1403587cf05e617e4b2495f719aa24744b685b517261e149b040c1935e018c04a86e502221da4b5f8c8d221230e4b7b8bb1073608dc1798d33214a276448e8927113e21bc444838918b2436c191406b950a01ac5ce406381d6030404a84590222441c3e896f72212018ca1f86d90e0a261cac280870fde286c398940714720be450b8a8504b6287439c4063821a025406080eb2212441c66a96f70222018c08284ab0d9a5924535891303aa1d1456740638b2a0be459e80632cbe46d2031c2f909b22cf4031859d157a06fc5d4410d8dda1b94088810d09ca2b4a086c6ed220e03ac04a8cd502220414b2491091951041688380eb012a335408891090dca592457240ebaaf6021cb8640c18dca441c06095792af60ecc3bd40c181d6025422c86e50222441c66a96b7021a26bc08287df2d7e1eac3ee968d0d6213243a6853d193a16340bc80c109561d7c2448ec0818303046819436820b03ac8838cd5021a26bc08887872d6e5bdc04a86d10dca2f9cb2482f903aa0dac5b88c7f037e56143db808702090436b5b80eb012a0444b5f964915a503ae3728111221203ac0ea8ae4820b192c50d40eba2125adc56740958dca02540759187020a5bdc8848c01021a31b2082c11108de57c43768c4303aa31b2075d187197a02563728095230e2b6a04ac6090dca044488396f7023603ac094812b2d7e57c4927810500d6195462a8c25173a0be485381bf0ce634f41d087831a360252095c6e501d62c02094c6e501d65afc09440eb81d6461c8838c0d16a503ae8c38afb02221954088918703aa5bdcabd89af07420ecc075919d16d5046e08891072d7e046cabc957b230e5a341d98fcd15e6328c0ea87851882282c622411bad7e046c094d6f70222461c0d089af170233241e18c0882375afcb7b86e50222441c08d8129230e04aa097c2f3228e08dc1cd96bc82571d9c5c08cc9181219540df8c9b13c61cda094d5f115e627ac8d5411b935e04443c296bf0f9e0be426b91871992302417986a6823327ac38b4113873638dc11d4111935e441c04896f71e320092086c077150902e604785f080ef0e6c012406f80de02e400b807680df01bc36a80b905fe005c39980890fae0cb40ae956702ba15ac43285f280df368c0908da305fe0cac17580b925ee005c044806f072e4a2400a80778bee05d2037c65d04dd005e336806f002e009c03b40ed82420192037c66d002e009c2e3806f0ee5009e1d78038802f005c3cf9068802f005c0378111004e03b426382ff072e33540b985c31c8d009e17f8111072e009c0898330804f043417f8111072e4cf48c18017094e019421780270a6d044608682ff0112090c12681110d4619740ed832a82230bfc35d86b3021a046408d80ed0222019208dc2ff021a02248e8806f023604a425e8cd516222d445aa8cef15fd04a617f833082370cc42534119887a1cb2089c177065901be037810d8242368a037c06f002e15dc3e2406f81da02e200bc2ff065a0bfc0ae806f002e161417f815d00de0434088d2671a39043617f839702ee0cc2037c6a30b71005e00b82ff0f7234740888396802f0574044806f05fe04349418243002d0436089810d022258aa086c2ff08760224127838f06ca043418c84bf052e0612089d2fb022305dc05c410d82ba15bc2718566821715dc39941099f9a28f2083cc8b0be60762014c4d90b421644257895b11ba1da417c81d5192a460401484fd04420bcc17d93c4820b347c0358d32816736bc7fe831b20b1017e0b98528808b07345028188802b057417485b900be006429e80a7087e004486480450a7a) (ReplayFast.packedGroup 6 0x23ac05d816b0356598c0e2808f0a86135c3c781a50e12318cac183b3033e39a40db81cf0ee21e4c42b40ab837604ac05d816b048a0654b3181c50ed202ac26b813b034909162e484590355036e1de80da848358740d240bb804e02ec60681fa81b70ed438680da8477199c299423586425c32117c2a922964f1c1df42238e12036a06cc0d9031a213c8fa808119261284a82421b84260e1a10bc1db0326004a10ac4a7236d058e0d08d9f202e45c43cd816317b2529c0b741638f3602246cf93450ac2058a0a5c23f029508363b3864f0d6d074e3cb86410f7d06d62a284d721e613fa0c8d13326fa09f20bbc2530e223f1c7788ea903223b84275808104ca213c649900123ea08a405182ed094603bc8374141842605020adc39b036904be361800881b75c443fa879503f61e7c3ab83af072605cc2df84b4815b02b460c40d3866a0efa05cc5b7135202e2041c113076204ba03ec0db0225006e0ce81a10072056c0be8177003601f49a6838b0b82074c2b3401b8022056c00d808301764982041c17d18c2020c98984808107023c2698ec115f5006e0bb801b0b8a034a00dc01b077e0a240bb817d00220e2c2e08009004a41dc7d28ecd04be020c33e401b82ee05f4a53801118c2056c19a947501a6009400d800883a709e40e990d081a7162429e91972395006e1c585c11b2a41dc7d28f8921524344766821d028a034c12f84651a92288c40f84171132006c2b6420782ba16e209bc0110e95003e0078136840b003c9154013801e004a100c00f05ed07f6007866483f7003c58c41f9801e1d720fbc00f207d03fe00780fe83e7003c5cf41ed801e30da0f4c00f100d06ae00781aa83cf003c55941df801e3f620edc00f12a90756007912883a7003c15b41d1801e1f1a0e7c00f242507360078cf88397003c4d141c9801e267a0e2c00f163906ee0078b108373003c55441b7801e2b5a0dac00f191d06be0078b2a8353003c57641a5801e2d220d1c00f18c9067e0078ac08337003c64c4195801e2bfa0c3c00f151905e60078b4082eb003c3bf4171a2ae05fa0b7c3072c31011e183804680ef01dc55740b381660f720b6c5f10b7217ca0b5c00f169905a6007811322e6564406d80dd2e3e1dfc0fc84c70ab618ba0b2c00f1aa9055e007847c82971c1c16b887f123d0526383857705b61cb20a3c00f0fd1050e0078b54828300fc0a292a28277151c3c288eb12c6154428941398d8a1ae422a845303f60c2489384e90ec504463ab832c821f12944d640e997f625d426f878b0de216843b8859122ba15ea014c7cb12d64b7440c400f801e00a203bcbab157d01d683a906f08c63aa2039d07320ea13d479e400f935e003c074807500e604440d087810bee17cc181859b00ee039c1e483a12cf501ce074928b135e003c0d0918717ca155c181807700e6039c3014077a30e5bdc0878e2480eb5bdc0748075221204440d089af0bee17cc2a0859b04ae003cb5f8b23127631fc6108077172d03a6b7b807504ae04ec2f489af2d7e461c0748f630e6a062400e813881d3461cb5f813b0bd2060c0c280e90c3e393209dc9af2dee461c0d085f106063d8c0748183021f057472640dd8be617b46b590c902be037203ad6bf230e5bdc88389af034225b408785b502da04e40c48e251ec601d209cd5dd2b4e1b8203ac0750bed043e3ee96c70fbd036ea1485b5021e036a09bcb2b15b22d52097c5b509c245cc25c96a12b2d04ae0888b5082530bf43d283b12be5046e13a8996817304342db80b8821f1d84183810f09cd013e37480b1030a061c0cc8011033a013c3918f41090e10d403281d103a65202022c0450495044e2da9429020a16d425c9611021a2de46d4968d169e131426391730d721b1435885b52b22138408d855b094e04a408987571a9a54ac29f41298d721b14089971f033624ca089c5fd1f5608a451b8757037504362da8da9021a1c442da94230226067c2f5913b0a6d044e8b992310b6a043426d86b90d8a1ac4ac884b92c222de438894230b92044c2ab83b913f61334b2e800900e604a46d08c83077e0b1414981ed235904a63888289057a091c66b81b713ba18948d68ad119da3b3c78692d51f15046e2da959109c25c0c29b952b0bd9044e2da84e12e0614dca9585ee821b1c442da942328520734a3b89b5230504160e694770be103ae06682ce81b71e9c260405d80ba3dbc7b885091ed5030621f843d0bdd0256a53901714bd0246213955a80d7057419040639bb60702030c2750452523c4cb8a4f13921c9c23c8f0e80971e5c3234049829230ec6f8402981225afc03089af005201245fb8fcd001e04446958971121e26bc3c082f90b221364a1585ff17e9012601496bf1f9a003c03085a102221e04024924f0ef2018c4fc89f7190e0be4224804a80c73f34007806102221bc40354049822200a4b5f8fcd001e01842d0804922120254031800f0c0e044204ac00f022231bc1888c6c80c71bec64340298222003c3c08fcd0052018603191d100c226bc7e68049001e0444b7b924f22120252031c061135e3f34024877900c65bdc088800f2d7e02563c08afb157a2ba459e8a890e7a2934179839b0c962d149bc93a91549018e3a68061135e044400796f72d7e2af45748a89164e0e6c11b82f30fc24af447d8b0c80c3018408882f9135e)) (q (ReplayFast.packedGroup 6 0xf400381b70036009c0a18579070a06ba034c03d00321b7472781a50186001c02581d90072009c0e28069032a052c0fe4069804e050c1d085a500d1011e34481ba807b012c0ec8027028605ac01e81c5008e2cbc0ca4047807a013c025816b003607640138143038a0c3c07480b1035e4b3418c8302807b012c027855f0aba0c84004801b0ee21e6404c816b061e076401c83a10a8200f40db83cd0c06011c0f581790d9602ac389808e815705e4013814302d61bc40558195016209f479481bd21ce1be432681a4815711641f4953d2c9e428201ec30f03b20e840138143066a15e41df81af007a05cc0ca81ab0a5212ac2cd90b68133013c025802702d6094c00d81d900720e842a0814305120ec416981b700121e34178944512e625c44ba8921111e2024979819527fa12ac10f81ab0bc60dd41a482cc811f009c04781428037009c0cf809903720324044804f028602ac1e6800902be067400d820103a60e440d2864b087e4824301870f036d02ae0cf8099037203240b5804f0096009c01981d900720e842a08143058602ac12982e305ca0e7c31a88af038a20c43c585a509ae2fec597897312e2065449088e111d20fcc28a851302f235a43b686cb09fe1b041a880de8157012c0138099037203240b581d900720e840278143030e46ec7ff86cf05de0e44325808e8133012c01c83a1009e009c0a18289076207540db878d1b2e16f4055816b22f625bc4508099079a260415782a9030e00849698bcb010a3b848de4099809e00440af819d00360e4421f80bb01321d6c3b08a9d02fa283413e818680371e6400d81108157022400c86d5079a057c17786848097013c2b08563046a012c2fc85fb02f24a840d2404b815e012c0d4804f0ab2071426b802702861e2c01c83a101560ec497c81b9033e07dc4ac40ab8096013c2b085630072009c05540af809e15640e284d7004e050c2a0864b015e19a40d285af037502be027864b009606a40c385610ac600e41d0802702f246740cf816301575c341c183be8097061c0278559038a009c0a1878b0ac2158c01c83a10a8219ec1d681b703721bfc1f781af039a22dc3f6819512e625c4057887711d205acb0d894b22be06940f183fb0f2e4a8402586490cee1aac267844d03421a7a027c04f074200e2027c7c5009e009c0a1864b0d0619fc21e816b02f21b2c94580aa809f013c05c81b7000e19ec9a28bdd0f8a06a4a96819f0eea05e4345923717ae08ac11381872032516413e83cd016204dc0f380b281774bac1958121045601941c192068173013c0d280bb038a009c0a187c50c96035c05c87fa81af009c102814281771f14325952d066a009c0a1804f034a1bdc3c48799261a39143e0819f024a1dd4178889302f206e48bc802702861e242fd897312e226fc490877d16c62d9c0d78187032a044c4ea81d9037620140b540b992e624bc50081ba80d306ec3fd88d10d11013e3e2930f033e009c0a187cb0c9619bc334816b02f217e4365804f0cf606dc3c682f100d245ec4b88c9f0efa135c0d781c5021a02ae0ec808f817206ea034c04f0cf606dc0138143075217540dc404f8cd205e4987819f004e050c0d4808f17ba013c0c38bd70742336c07f404f811e4c3c0cf81a905e619a40bc876f0cde05ac36585f90c96009c0a187cb16fe06e407f8239015602ec0ca8b67123a22f40348819128e11143c593fd035e07140ec95c3009d02ee337816b0cd205e40478b7f004e050c07f81a9261e067c17986cb0cea19dc0dc868d2a5a05ac3258027028606ec05c81d90c0a17c42fb859b099e02ec2e381c521ea1e2c3f540bb92be07fc23f40ab8d96009c0a187cb09ae13640e281af037602ac0ca942303b202e62d3810e815717e4b608b66811f4c3c0cf81a905e619a40bc876f0cde05ac365864b004e050c3e581b70f1a0e948bd897312e225d44df8c9f1012183c26b84d909da13c40e281af021a0764b8e81ba809f1f141e686770cea06640ce8064804f009c1d98038804f009c49780bb02d6036c0dc86f5036e013c0d281570f225b4caba8633025605e4325879517c1013e95c804f044606dc36f81d9004e24bc05d816b01b606e437a81a502ae1e44b6995750c6604ac0bc864b01ae150410881bb0f9206ba027c1b7004e24bc05d816b01b606e437a87ef009e06940ab87912da655d4319812b02f2192c5f0404f8176036c043800904021fc43f7859b0dbe0764013816b009e06bc2dd81bb1376065405881dd04fa318c0eb404f8176036c00482010b3606ec01388cf017605ac06d81b90dea12944dd8447032a126405891a307f609f40d99296804f023c0ec80bb004e06a4b888901114a036c0dc812f076608040db894102c2013c0ca81a1017605ac05c81af2e220ecc05586b5127e17c2055c02703f5023e05d816b011e12940dd408f804e023c45280ab035e167c0dd40ab8b3602ac0e781c50b4606ea0e7c0bb02d6138495e81950d9a0ecc98a88810256244c0d240ab8352036c0dc81b7128205840dd85a3184e0712047c08f0352172448b8901039e177c2a0854305f2071409580ab027704ec0d740ab817602aa0e7c3ef028d023e04781af120204eeb2281ba811f172448b808f0bbe04ec17c812a8277150405d8543038a02ae62d85bb1352309c95c8b06811f06ec05587cf0b92) (ReplayFast.packedGroup 6 0x213c4178e33004a00340188d4f291652a41d5823d1b2e3e540398f3c806300340088fc7017200e47548e211de2032c0c6884d23e6214c4289077006207642e79074806341dc0ac80111f8e388477880cb017201d403680a91b5205b4882809b044a419c83c901f0062015203ac15901ce004417182750642499480080c120da230c83c406d81ce57249ab801d1f2a4e3c145906c801b00447e39073001a41dc2e985f103b100360088fc7017200e47548e211de2032c0c6884d10c2211445f808700da3e547328085051200341bd83ab02ce281407a8f3c801b0efc19a8353001a407a039c1c303ee09d4800400d830603140aa8101294e026ca86850520f20034836406d80723aa40bd8072807302cc0088fc70172034471980252286213c8fa80af04a601d47b9803907560d5c0fb8a2f202e36aca3c818100d900e603a8f73013e00445028039015a05fa03ac0111f8e02e48a1884d108a021c03a833500723bc40708dfd055e402405f8f9506f601fc851403980223f1c06880b92286213c8fa80af04a621348f9808700722eba03ac02500223f1c06880b92286213c8fa80af04ca4004114884d107202cc2e4809f010e0124093932b1e7a001428280a31e22081c03a40b380223f1c05c80d1013e00940cb884d109e20e48fa80af04a60994800822901763dcc0ec80c3066a0ec41d58127016607dc0028dab014605ac03a84c5014d030e05d8f7300223f1c06880b9032e213c8fa80af04a6027c04381851bfa3bc496a8039851200e205dc02500223f1c06880b9032e213c8fa80af04ca4004114825310a600ac04380bb140a07840618da301e25594952901f00464f1c064810503b1032609e8e33255a14ac298906d0ec643bc30d9078818702e41df900905122f3c77840bb804a00447e380d10172065c42791f5015e094c04f8e3307560d5c05d8189018607cc9838cd4818700940088fc701a202bc13290010452529c719815502da14ac21940bb847a062205cce3302a2080c7709073047a2812059c253004a004438887f702ed02be6f480a11f2a0204056cdfd1de102ae114811a81331b1435d86b308f22b2a047c471227501f623a95c880db4ebc83b40699f8e3f9c7d18fee80bf009c0a1404f82a2063c7ed8852806f1ea42b88009809e04ac0d78009022616d401b8179097245cc03e80dd02d208ec3578671070100de304817500f900260e2802702861f2c0dd820508861bf48c4897312e225bc474890f00be002436e86d7030e05e40d685f90ece06e4b6b81a9073206dc3c087cb00d9002602f8703038a009c0a181bb231225cc46789bf12de1bf422182050faa1f2c01b806902f217e436890e104621b1c229840d00121cac3258b668013009c0a186fd0f9617e48c4896f08861b44870876712e2243c4748973119e26fc3c081c90396127424c849b07fa0024a8987a5036e01b626b93092b520ce44a740098ece1e04388864b0e523c043d8972b001208742a58255051a03aa034c02702861bf4a0b90f10cce127424c83fb2a264e743a387a52a160b7c9fa405f838a009c0a181bb231225c4474820500bd013e0958027028606540d786db097e113ca11963f11c61f540e283e3037608148c4897111d2013c0bc941700bf464c0d2404f804e050c8c48973125e26fc3b38a03034a1c0ca1d826b148a192cb008186809701bc00b80d4807b009c75b927702c900e60a186ff003700e400d8027000e04ac0db8165079a00f41b5819f002e368c691818a807b06dc01380070372050c1d4812b0f0245e44b8890f079a06844b44039803606e40138143036e0ea40038165030e08cc09587810f9607240e582c3002201bc0cf876b06d60bc444881e522f21ed47e38e2f12e625c40a88877111e243c906829f17221ecc28380fd019610ac9384033a06a3ea200dc1b9004e050c0db83a9000e061c095878102d608048bd86cf00121b044b98971002246ec330865f10ee2484487894b0e36078c24e801b033e06dc0e481cb21ee4b4c77092ee80370dac4f885410bee46340ec4007804e050c02780390742012c0ec801b061e00f40c3800702d61b3c01981f70cf60eb40db8201288a25cc49083510375001e01e81870036012c01c83a1004e050c00381b70f1a01a40dc86ff0466017c3f6897300da41f40f1919b02ad017e01383bf0286166c02f81d080db00f40c38039003601a40dc8233004e050c37f8007077e00641d087cb00da098404781790bf224e40dd844707de06ba047c92f10ee009c0a181b90dfe06dc3e590f1034a055c2fd834f054206ec24a893880db24bc43b803d030e00e400d8069037208cc01381430dfe001c0db8019061e012c1d087cb1c6e023c0bc90f1185e188403681a502ae4794a2b834f054206ec74b849504c64492047ce3710da26fc01e81870072006c03481b90466009c0a186ff000e0efc3e58b630da643ac62c864b1272116c0ca81bb1aee430496581ae80d3001c0db82f10e22061c1d08027028607240e58289075a445c0d481df02f208dcaab919d037e1b4c45288a3137e21b444290eb244a09a45998425043e0da4168403d809e00f400380190daa1b7472780690abe023c16b87071cf20522047c04b009e01a40478039007a001c013855f00321b541df82431fc633c4056810a811f012c0ec80390742))) (q (q (ReplayFast.packedGroup 6 0xc402c805b00023a440738053082e00947d68315005e3db40aa8065045a3fbc034841f0a4a3f5a000cfad0432009418a82650002225c1b98379066a1ea4031837b03263692018c011003a00c46cf832b06520c04b85803b140a4b4a01dc011003a00c46cf832b06025c2c7db80410ec20ca408f800d1f5a08640128315005e00b453b812104ca3a440738039045a026c6ec828700ca3f84045843f1dca3f9c06790de8073007400880251b3e0cac1948fad06025c2c7db93ef001a086418a8fef072200e41b98a05245100e644a889710c2216453f81a280630034008801d1f5a00e4012401d801a009400e8315033e00c419582ff010e0efc157804d0076003400e8219005e053c19491c7082e04841c1403ba75a00ea02ad48f044a0a8c4e489968077032c018802d004a021c01d83bf036e07dc154811f0652048409a8020807700447e7802d1dda523c0658d7d018e00c40068025003a0c5404383ad007654fc76c8f0d00aa08bc76d8ee9004204fc9d0884080ab35f41c7838d13920cac7ff91bb155a3eac010403b875a523c5028033071e460c4e491ba806700440c14031801a007401283151b3e067a000c85923ea0c54132800101410076016802500ce00b4006802500623fc400e83ad055e3b9c03a805d1ec20554039401d80623fc4006802d004a021c00883bf00aa00748998077002201bc00c800d005a00945028f2f062e2afc01d9477202a00cc17c401da376017477380e11bfa02fc7c7801d1b8a04d47b0405d816a01d47b08a05230600ea018c0311be637dc006814f005a00941d082c303c60894154924700ba4f1c6fe8ee700f2265c1768e9501de020413382592026324c8de8701091621ca03cc2a9068e078c018800d010e0e8400c812b05861a6c03c836b036d01e654891610dfe021202ec2a9068e078c018800d029e00b4012808707420b0c0ed80130f1a017400c8079042e2a5437f9675010b08cc8ad407982b62afa02ec22503c60b0c469899705da3b9c74a80ef0102096480991bd164a41f2018c05d044a0aa4881803106f600b40fb802480bb00c41bd802d004a017403c4055819601547108ee680f33fc4006802d14ee0d047b0803106f600b40128a0500e70ca40fb4031805a0034012808700623fc40368a7706823d8403983ad140a0ca4797831716bd01ce53b83411ec200941df8db7140a3cbc18b8a7480db00b40128067875601766cf81f6806300b401282250552440c0188035875607da018c2250552440c0f1800d029e00b401280870742004453b9247004600c4797805d00da4f1c6fe803500cd01b65b98b5e80bb00648dd812280630c5c07d8b5716d203cc07b87e70f1a0d2a016c00d004a021c008825305c60b4c173802d06f60eac6db824300ba01340318067029e032c0188073248e08bc01180351e5e0c5c07d927901e622c4456894902e63d84410884f0b7a04d40368197202a01e438c85c90bba4ac2039c0251fe201cc18b8f2f140a01de7b08075868206da039c37b04a600941ce88ad109e4f3a018c025005e0c5410c839d115e226442d881306f200c40e3820f082e1ea432d81a70c121a44b85903680cf00947738315073a22bc42d8031041e069cb858ee880c700947d68315073a22bc42d8031041e069cb858fb680bb0b4c0c840559f5a034474a4035819605ec0c6881d00d900c618a8219038100b616982e304a600340128011005a00c47af8fad028a0c5410c803506e6225444b883910b207040058dca806b0cd4969910300b900c601680311bfa0b9c1728253001a00940438011029e01540818063066a367c0bd81232b4e575401a84eb00f2019c0cb884f10a247d444c806d062a08641b9406d9dce49bc74a40678b92327478890cf22361e9c033853a80c70b4c04383be80ab00b40188dfd05a6094c0068025010e034c0a78055062a08641b98895112e20e442c81c100164f146e58f1480ab3d847738f2f01960122016c0311bfa01341698253001a00940438011077e0cd46cf835328b20c94031814f00aa3b9c79780cb005a0c5ca448387082e153419081592029015618a8373112e20bc42c805480c73eb47db8f2118be1af4107403185a6021c0188d9f077d01760128f5f1f5a4b4c0a2831504325c2c03b81a70f52018a01dcf8f1dce3e9c797403185a6094c0068025010e00441df8335007600c470b818480770cd4a2c83530076053c4fe832506e6225c417885900aa3cbc6df8f8e80ab0704107800b27b23cc201dcf211f1a00ec7d64031806200e618a819e80633eb47b08ee719663e3a006c0391d52039c0088fc7004a021c05c8e211de2032c0c6884d109e20e4422882f001a3dcc03682e704ea02c4018900101263cf40bd8f95018a2e2c02a913b00b901b60068f7300223f1c05c80391d52388477880cb031a2134422883923e6039c036907700e63e545c58f270b5221c2039c17b26ae3cf483a810709f211e4833406d801a3dcc0088fc7017200e47548e211de2032c0c6884f105e21344228839004a021c02a8f9502f63cf40a98d690a0a077c0b985c680ab2e2c6078870806300347b980111f8e02e401c8ea91c423bc4065818d109e20bc42691f301ce009417182752002024c79e820702f605748378f951382527c836400d80223f1c05c80391d52388477880cb031a) (ReplayFast.packedGroup 6 0x3d7c74680d1031a213c8fa80a128b602047ab8dfd1db1004e0178013003244cc76c4019802200bc7af802d1d1a03440069229031a213c8fa80311eca084c020802b13a6105c6da8db900260e8404091bd1926541405082950532571422c849f12e63e0c0778989099600640048e5d00bd00c6008802f1ebe00b474680d11b76004c0069229000206c49fa9457066a0c3c0c6884f10a247d444c837304423e2ca9f807107a618e47c18f7f012e1184a828ed8805f004c000802f0062015c01993f528ae43b48988355066a4a8404480010452021c008932b0a0a36ac01c80ef05da19146ba4039a82e3ffc2b585f71e2100ce00680310426088402b802f002600b400090371d3654fc81880331dd20fd4040884f23ea53540518327205500ce00680310426004c11090371c1e000411480e105da554c38f8096806300bc0168011001a48a40008031249a44c422b803306823a6c068802b1c1a382401f80010452009400883f513a62134427841723e647d401c8ee901022ebca62950501422d64380844304b21aa44058c7c807304844164033800200c4926830f005e00b4008800d24520dcc44a88991072214407183f522863f3c6fe8e8e806300bc009802d0022003491480010452009401891bb1ffe0bb441680c701de00e41fa8851113200cc1b94039807e48a419a834127ea3a6c8188ee900560364992932f2056187481b4031805e00fc009802d002200349148001045200941758031066a0d049fa8e9b005603441fa89d3109e105c417806520f63cc40ae9033084e10ac818953f206d00c60178013005a0044006922900623f3c6698025006706dc1d581de80630bac000800d1bfa00c41b9830f28d65592018c895113220e442880e322863a3a017c013005a004400692290002007489980111d2200ac6f18001001a3f3c0178fe1006208841098fef1f6e06c49fa945722620d5431d8071202e223494c8fd3054e11840cd403180223a440158fcf005e3f847728081007e0004006802500f63c840188fef0066106c2108fd71fa60f549cd40338056203ca4491f5061e53548c58fd2806300447f08e911dca02047e7802b00020034325842924c6454ca44881f24f60c3ca8294d5002a559422c8fd31ffe4752017c03f000208a40068025002203bca9f82ed1fde088403d8f21002a3f9c93d842b22a5004e0168011001a0004012828905ba0b7c1d682a907620abc0188033002600740db40139f9e48a40178e8500423ba4015801304260c3c1b98387028222542e4886107b2446c0f883ff1dfd00ce91480328063004401682af05120034914803100673d7c76c8e8d010246f2018c011005a0abc7e7804d07620aa41d682df05ba0a240069229000208a40128031003a3a447db8ee51fc22b4c009802b017a084c187907b29123c8420b80ec806301340178e8500423ba4781802b15a6004c109830f291212b41c3402f836e46f41a080811d3500b6008800d24520094016802f05120eb415882a505520abc0198021019600c401c83411cca077c8de8f91000a05ec6828f308073013400892291eca3e0c1098dbb019606348de885300fe53ec03e8f7e806348a401c8dbb006100e61a08e0f006346f403f8a2c805f00b4000800d004a02ac70b801f005e0cd49fa8021006232c401a4031819600640088031068240c41fa884f10a220bc83d8f31002a17dc81985dd02122cd41b680908063013400892291eca3e0c10980311f06505c3048711032e4c944288f7f118218747c584290cc64534686402f800202ac70b801f003200b4008800d004a00bc76c8dbb019600d4a0b90ed1eca084c01c8387061e0c5c7f68f15002a40d466a40399f0600c62ed8f86805f0004055802d001a007c017808d02f600c4a9f8035220a1d24b534031802248a4a0b90ed1dda00fc02483f526563b447988f51109a214c282821329f654947a690ff1e9d00be0558031006a3bb4693802f0092005478b402f9dda349c7cf80ab0e220044017830f1f4247e47f68459009d00d6a9f8060806335f46598dc0805f3bb4a0b8d2721da3e448fc821a803f0064008924d08ae42cc00a801f1f8a40d40908cd50c8a3272016c011001a48a40008f5f003a00cc0558e1700623b94017817b1f1a03e46e58841113a00b49269131061e3edc1098372805b00346e5883f0002004401694c924f61874a9f8fd30a063f82017c001015600340128011005d00ce1d881b680630044000800d004a02ac70b8015005f3c8475680f3119a00b611082131fde3edc33390ec803b0cd493e92d2800300340128087002200b400e8de31f5a0c5410c803100b2016c0008e91006a3c84036802f00663d7c07993c525a6089415492470546082402a8997003e1c0c7f0807d08423f4a017c011003a021c006802d0062016402d80011d22039c02980251f5a0c540178de31fce01a42138423083a3f847e98fd7291e54fc04c871d023a023a019c06d006a51dc0194035805a009401c803500220074043800d005a00c402c805b00023a4407384171bc600ec02e92d3044a0aa492382a3041201547d58997003e1c0c7f0815d00fa2d9202ec011003a00340128fad062a2ab401cc011003a021c006803100b2016c0008e9101ce105c6cf832b06025c2c01d92d30072048411680648077004400e8087001a)) (q (ReplayFast.packedGroup 6 0x7e2009c003285206ba005d3db035d0026004805e8007017c00180098dfa06ea001c003038a017c003812b0f02001419a81cb039206ec102918912e625c443b88cf124223a44878009034a1e9426b930911ae56a486e80412d2a03e41fd83fd23d2372c325870b2bf220fc0dc81e301ca027405b84a920fe0a72004c0130ae2002c02f81c5037646244b9892f000e04acb93800880270714003812b0a8a017c10281bb038a46240d784df12e2243c474800302c2001c0958781000a0cd40e581c90b56470c1fd840107fa03e40d290d50372004cad490dd269e47a46e5864b035220fcafc80e503c60df2009c0050f4a017c003812b0f0200ec32580230f621d9c0bc400b838a001c09581d9004e171402f853d0c15000e0e28027000625bc8cc8013035e0ae400540138faa00640d4800312e2243c47488e112e621dc0e2805f000e04ac3c08005066a072c0e480130f4a005c0cf82fd242e13543b495a921ba192c11093a9037203fc37f823902320cac0da836102de10940f184b905360a842cd80cd23d2522200bc1c5000600640d4896f114225c402f82f31bea005c0dc401392e624bc003812b034a006c2b8896f114225cc4678971000e004c02f81a9000e04ac002820d02f20054000801f030e08dc014819f0112590c80b402985e6077c1c4401f800e04ac02f820d02f21594023819480375c9c0dd401980be0814002800312de46640e29697035e002e00594468007017c00181c4802f243c003812b000a017c3e5876909ae437499a8240802700240ec400b888e06ea002c005000e07ea002c37b00be06dc3c68037032a006c003812b005225c4487800b033e00140ea400b86d622ac4b4864b001500160db8037032a006c0148973125e001c09580190002005c00281792b02069400f8012800b006c00b805f036e0ea437f8289006e06540148971121e25cc4978877000e04ac000878d03923adc024802d030e076417c8969034a082c0ab823323020db41b7834f0542192c6d18005263633f4817402980be1e343f381b9049200d40dd8ca1035d006e003812b00be1bc41bd81b70f1a00a40cf82ff25ee07541d49675029a05e475b801a8053017c1f781af09b206dc026800702560dac3b882f10b921bc43c68027039607240dd800f194200a453689711286256c32f866103421df41b886950502377a026c05f036e0fbc0e881d90ad225bc8cc813a806f0fbc01b91a9035e06dc013805f0372003c5c74037836e00dc0b9805f035e1bc43c68027001e464201bc04d006e076402f8007025633bc0dd4037806e001c095404d88b2017c0db878d035e079c22081ba809706540ec81d10af900de01b816a8093012c0b54009801205aa022c21502d5005e00b816a80875a940b5400b801605aa020d6c902d500fe5e1816a8077544c0b540399fe605aa01aca4702d500ce8f5816a806312f40b5402f8e2207a2016c8a902d500aeb94816a804b27340b540238cce05aa010c70702d5007e381816a803b1b740b540198db605aa00ac6d702d5004e398816a80231cbc0b5400d8b5a23f2005c0012e0d00160218cf6800746240dd400180a2004401280010006002c1d58005012a529c0fb82750311001600583ab0762000c0008229004a0e84098800501ce09d471080ab003e01940fb805f2e0a55b44f581a5032a06bc0c382e103510016005800302620eac1d88025010e0e84008800503ee050c173819f000e06a409581b902d61e0411c917b12de228492f816102e10016003800b0756004c02f9017022a27ac187800302620ec419a8001000a08a400683a100220b0c0c381c9039606a409581b9035e1e0437f84d90ed25a644b9897110ee2484470917526da084c05a8fcf002a0bb40b580ef1616192c3d781e909fa13fc97f81e707c64c4200ac011014e005420b92268027002c044800104520e8416182e505ce49dc052805f025605e49f0816a8017000c043800b28ee004c1c6868d02c9004e0018a0500020cb400982750089004e001800b002251dc000802503ee1f5c1d68045006a0312005c003140a0004012801102fe09d4005832d03ee4f1cab2400b8022000c502800102fe09d40058229010e4a943468da302c9002e0ac85bd21ee002a002c2a90009002e0119564800b0d4c9fa400380320004009827505ce0b4c1298011001a48a41148025010e00b47e780031bc600747488ee500560204050881f106220f483d812d1e4214140028fef00164a3431b94df07b6281a005c43f00d5001601f822124c628ec7f082071fcd000e01f827504a600941fa884d109e214441c886123ea20bc44c907b005e00c40028d631d12040c010932b1b961414001800b00663a6c0d893f5069a0d5401c82211d9e364431c82830ec500e68e38f7906e6152418795a71d8900ce282821303de471c31583ff082e104c75f4021866a0d049fa8e9a800b213c8fa884d1072028400280811b960cd49fa802080633a3c9378eda805f37146938de9005d00b6000801304ee09d4016803101a22b346b182b4806300040098275002200b47da82771bc60ad47f0402d9bfa0064000801304ea0b941698253001a0044016801d1d223e3407c8de923fe372a016c02d1d1e3714693802f8ffa3a6a016c3f5109e47d4050807f017d0066000801304ea094c008800d2452) (q (ReplayFast.packedGroup 4 0x17c003812b0f020dec0058013035e00540088013035e002c4b88973124224bc00280030f4e017c003812b0f0200341d08019034a17ecb0a81e32d72005a00cc009000600145bf81330d9e061a006c1af00be001c095878109b20032008c013035e002c1bd896f1142017c003812b0f02004400ac1b901fe37d43a1800d801a06ea008c01b0002004c0d7800b06f625bc450919912e624bc00280030f4e001c095805f00420ec400c8029033e04a489e96b9034a04c40f181f52d3e25840bc864b002a004402280310095006600283b1002606bc4b9892f12e2017c003812b0f022dfc01581a503c617ec00c401b802606bc4b9892f12e2017c003812b0f0200143528239046e06e40c383b116fe00ac0d281e300335a7c0bc803d002f067c179877c8027002c1bd896f1142001400187a700be27ac0cf82f31bea06e41d880170002004c0c382370051004e11f8012802f25bc450805f0016001400189eb033e0bcc6fa81b9000e0dec4b989210106076400b802925e62dfc0ca81a5005e1a8200bc00507620024001800700be1a6411b8133030e00bc97993fd0329004e3ea8025004200cc00e803f00224df46c481391b22010a005c00302c2004c0ca800b000e017c2b881f9028e0004b86401382c2001c095805f037633bc0ec80130b2a) (ReplayFast.packedGroup 3 0x5800500be001c0958781001200043f28003004e5844007400b800a017c003812b0f02002400091790fca000c01380ff0106003a002c05f000e04ac00081d91a4a06ea000c00b035200141d5971100220034000800b035200140ec80130c9600e499e401392e2243c02f800702561e048c04011801606a400280070256017c1d5897510121274b4b9711035e074492881d8801b001400581a9060a25cc49780030f4e001c095800d076e0e640d2961503c60d72006c00b035225bc8cc8973124200240018005004e4b1c0c381ed0d9e1c6c0dd84a3094a06540ec9423035e003c26c8447022e1602005c96f1142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32495 : (runProg 6 (evenMask 217) (s32495,get4 s32495 0) p32495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h79 h92 h94 h96 h103 h106 h110 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32495 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R (R (R Z7521 u64 64) u92 92) u128 128),(R u1 Z4 1)⟩,⟨Z961,(R Z4414 u62 62),Z961,Z961⟩,⟨Z1782,Z5357,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6430,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3550,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z176 1)⟩,⟨Z1125,(R (R Z4913 u15 15) u79 79),Z1125,Z1125⟩,⟨(R Z1972 u110 110),(R Z5564 u62 62),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2707,Z6726,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z415 65),Z3738,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5001 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2161 42),(R Z5809 u62 62),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u53 Z2822 53),(R Z7023 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z3966 u62 62),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1453,Z5137,Z1453,Z1453⟩,⟨Z2321,Z6106,Z2321,Z2321⟩,⟨(R u57 Z3000 57),(R (R Z7277 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R Z7594 u94 94),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4511,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5393,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,(R Z6498 u92 92),Z2607,Z2607⟩⟩,⟨⟨(R Z249 u14 14),Z3591,(R (R Z7807 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1155,(R (R Z4931 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2032,Z5676,Z2032,Z2032⟩,⟨(R u53 Z2729 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3778,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1312,(R (R Z5029 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2222,Z5836,Z2222,Z2222⟩,⟨Z2895,(R (R Z7081 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z4114 u15 15) u62 62) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨Z2404,Z6182,Z2404,Z2404⟩,⟨(R u121 Z3038 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3428,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z4671,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z5443 u103 103),Z1871,Z1871⟩,⟨Z2660,(R Z6614 u110 110),Z2660,Z2660⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3645,(R Z7837 u110 110),(R (R Z329 u79 79) u103 103)⟩,⟨Z1181,(R (R (R Z4950 u15 15) u62 62) u79 79),Z1181,Z1181⟩,⟨Z2071,Z5699,Z2071,Z2071⟩,⟨(R u117 Z2749 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3823,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,(R (R (R Z5045 u15 15) u62 62) u79 79),Z1349,Z1349⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨(R u57 Z2927 57),(R Z7131 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z885,(R Z4247 u62 62),Z885,Z885⟩,⟨(R u96 Z1640 96),Z5221,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2450 u79 79),(R (R Z6292 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7439 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,(R Z7699 u92 92),(R u68 Z160 68)⟩,⟨Z1091,(R Z4716 u62 62),Z1091,Z1091⟩,⟨Z1937,(R Z5501 u62 62),Z1937,Z1937⟩,⟨Z2684,(R (R Z6672 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z366 68),Z3710,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1218,(R (R Z4971 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u121 Z2121 121),(R Z5731 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2785 117),Z6940,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,⟨(R Z1391 u92 92),Z5076,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2285,(R (R Z6026 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 Z2944 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z916,Z4302,Z916,Z916⟩,⟨Z1706,(R Z5308 u62 62),Z1706,Z1706⟩,⟨(R Z2477 u64 64),(R (R Z6346 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7478 u64 64) u128 128),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3337,(R Z7526 u94 94),(R u1 Z14 1)⟩,⟨Z968,Z4480,Z968,Z968⟩,⟨Z1799,Z5362,Z1799,Z1799⟩,⟨Z2560,(R (R Z6445 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z193 1),Z3570,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z193 1)⟩,⟨Z1129,(R (R Z4917 u15 15) u79 79),Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z5576,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2714,(R (R Z6747 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z424 65),Z3750,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5006 u15 15) u79 79) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z5816 u62 62),Z2194,Z2194⟩,⟨(R u117 Z2843 117),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z4067 u15 15) u79 79),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1472,(R Z5147 u103 103),Z1472,Z1472⟩,⟨(R Z2344 u110 110),Z6122,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3010 57),(R (R Z7291 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R (R Z7604 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4599,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R Z5401 u62 62),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,(R (R Z6518 u92 92) u110 110),Z2611,Z2611⟩⟩,⟨⟨(R u78 Z263 78),Z3596,(R (R Z7816 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1160,(R (R (R Z4935 u15 15) u62 62) u79 79),Z1160,Z1160⟩,⟨Z2040,Z5681,Z2040,Z2040⟩,⟨(R u53 Z2736 53),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3784,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z5033 u15 15) u79 79),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2226,Z5843,Z2226,Z2226⟩,⟨Z2904,Z7089,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4120 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,Z5183,Z1571,Z1571⟩,⟨Z2412,Z6213,Z2412,Z2412⟩,⟨Z3052,(R Z7400 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3445,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z4681,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z5456 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2665,Z6634,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z335 4),Z3675,(R Z7843 u110 110),(R u4 Z335 4)⟩,⟨Z1192,(R (R (R Z4955 u15 15) u79 79) u103 103),Z1192,Z1192⟩,⟨(R Z2077 u103 103),Z5704,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2753,(R Z6879 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z557 4),Z3829,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1364,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1364,Z1364⟩,⟨Z2250,Z5978,Z2250,Z2250⟩,⟨(R u121 Z2931 121),Z7140,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z891,Z4268,Z891,Z891⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5256 u62 62),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2454,(R Z6306 u92 92),Z2454,Z2454⟩,⟨Z3105,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3527,(R Z7713 u92 92),(R u68 Z164 68)⟩,⟨Z1098,Z4727,Z1098,Z1098⟩,⟨Z1945,(R Z5521 u103 103),Z1945,Z1945⟩,⟨Z2694,(R (R Z6685 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z373 68),Z3719,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),(R Z5742 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2789 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3875,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1397,Z5087,Z1397,Z1397⟩,⟨(R Z2291 u106 106),Z6042,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7238 u92 92) u94 94),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z935,Z4344,Z935,Z935⟩,⟨(R u42 Z1729 42),Z5322,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2489,(R Z6362 u94 94),Z2489,Z2489⟩,⟨(R Z3234 u64 64),(R Z7483 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R (R Z7538 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4492,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R (R Z5371 u62 62) u103 103),Z1815,Z1815⟩,⟨Z2582,Z6474,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3577,(R (R Z7775 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z4921 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1985,Z5585,Z1985,Z1985⟩,⟨Z2718,(R (R Z6792 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z431 65),Z3758,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1290,(R (R (R (R Z5010 u15 15) u62 62) u79 79) u103 103),Z1290,Z1290⟩,⟨Z2207,Z5824,Z2207,Z2207⟩,⟨Z2859,(R Z7042 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4092 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1495 u94 94),(R Z5163 u62 62),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u42 Z2349 42),Z6150,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u57 Z3014 57),(R (R Z7331 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3415,(R (R Z7622 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4616 u62 62),Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z5407,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z274 78),Z3602,(R (R Z7826 u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1164,(R (R Z4940 u15 15) u79 79),Z1164,Z1164⟩,⟨Z2052,(R Z5691 u62 62),Z2052,Z2052⟩,⟨(R u117 Z2740 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z529,Z3792,Z529,Z529⟩,⟨(R Z1339 u94 94),(R (R Z5037 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2234,(R Z5858 u62 62),Z2234,Z2234⟩,⟨(R Z2909 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4173,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1584 96),Z5189,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2423 u15 15),Z6224,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3073 u64 64),Z7415,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3471,(R (R Z7687 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1070,Z4692,Z1070,Z1070⟩,⟨(R u117 Z1907 117),Z5482,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2669,Z6646,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z345 4),Z3686,(R (R (R Z7850 u64 64) u110 110) u128 128),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R (R Z4961 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2081 u103 103),(R Z5718 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2759 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3837,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1381,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1381,Z1381⟩,⟨(R u42 Z2256 42),Z5994,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2935 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z901,Z4288,Z901,Z901⟩,⟨(R u1 Z1663 1),(R Z5283 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6326,Z2459,Z2459⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7466,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3536,(R Z7724 u92 92),(R u68 Z168 68)⟩,⟨Z1105,(R Z4732 u62 62),Z1105,Z1105⟩,⟨Z1951,Z5531,Z1951,Z1951⟩,⟨Z2698,(R (R (R Z6697 u64 64) u110 110) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z387,Z3726,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2141 42),(R (R Z5752 u62 62) u103 103),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u53 Z2808 53),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3883,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1410,Z5107,Z1410,Z1410⟩,⟨Z2295,(R Z6058 u92 92),Z2295,Z2295⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7245 u92 92),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z942,Z4368,Z942,Z942⟩,⟨(R Z1760 u106 106),Z5332,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6394,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3257,(R (R Z7500 u64 64) u128 128),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R (R Z7566 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4504,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5386,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,(R (R Z6489 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z218 65),Z3583,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u65 Z218 65)⟩,⟨Z1148,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1148,Z1148⟩,⟨Z1998,(R (R Z5661 u62 62) u103 103),Z1998,Z1998⟩,⟨(R u53 Z2725 53),Z6813,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3762,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1302,(R (R Z5025 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2216,(R Z5830 u62 62),Z2216,Z2216⟩,⟨Z2882,Z7068,Z2882,Z2882⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4104 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1499,Z5169,Z1499,Z1499⟩,⟨(R (R Z2372 u14 14) u62 62),(R (R Z6166 u64 64) u128 128),(R (R Z2372 u14 14) u62 62),(R (R Z2372 u14 14) u62 62)⟩,⟨(R u121 Z3028 121),(R Z7359 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3422,(R (R (R Z7642 u64 64) u92 92) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z4652,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5414,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2646,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z302 u15 15),Z3633,(R (R Z7832 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1175,(R (R Z4946 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2056,Z5695,Z2056,Z2056⟩,⟨(R u117 Z2744 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z543,Z3805,Z543,Z543⟩,⟨Z1344,(R (R Z5041 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2238,(R Z5864 u62 62),Z2238,Z2238⟩,⟨(R u57 Z2917 57),(R Z7122 u92 92),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4188,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1592,Z5204,Z1592,Z1592⟩,⟨Z2433,(R (R Z6231 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3086,Z7428,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3489,(R (R (R Z7693 u92 92) u94 94) u110 110),(R u4 Z154 4)⟩,⟨Z1084,(R Z4702 u62 62),Z1084,Z1084⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨Z2679,(R Z6658 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z352 4),Z3692,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R (R Z4965 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5726 u103 103),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2781 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3854,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1387,(R Z5071 u62 62),Z1387,Z1387⟩,⟨Z2274,(R Z6014 u110 110),Z2274,Z2274⟩,⟨(R u121 Z2940 121),(R Z7191 u92 92),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z911,Z4294,Z911,Z911⟩,⟨(R u65 Z1694 65),Z5291,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,Z6338,Z2467,Z2467⟩,⟨(R (R Z3205 u110 110) u128 128),Z7474,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3543,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u68 Z172 68)⟩,⟨Z1118,(R (R Z4907 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1963,Z5553,Z1963,Z1963⟩,⟨Z2703,(R (R Z6708 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z398 1),Z3732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z4996 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2154 42),(R Z5800 u62 62),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u53 Z2818 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3910,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1420 u32 32),Z5129,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2316,Z6094,Z2316,Z2316⟩,⟨(R u121 Z2977 121),Z7259,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z952,Z4407,Z952,Z952⟩,⟨(R Z1764 u106 106),(R Z5352 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3261 u128 128),(R Z7516 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7522 u94 94),(R u1 Z5 1)⟩,⟨Z964,(R Z4415 u62 62),Z964,Z964⟩,⟨Z1787,Z5359,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6434 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3563,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u1 Z180 1)⟩,⟨(R Z1126 u94 94),(R (R Z4914 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,Z5565,Z1973,Z1973⟩,⟨Z2709,(R Z6727 u110 110),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z418 65),Z3739,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2162 42),Z5811,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u117 Z2833 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z4056 u15 15) u79 79),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1469,(R Z5139 u103 103),Z1469,Z1469⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨(R u57 Z3001 57),(R (R Z7282 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R (R Z4546 u62 62) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R Z5395 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,(R Z6502 u92 92),Z2608,Z2608⟩⟩,⟨⟨(R Z250 u14 14),Z3593,(R (R Z7811 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1156,(R (R Z4932 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2033,Z5677,Z2033,Z2033⟩,⟨(R u53 Z2731 53),(R Z6831 u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3780,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1313,(R (R Z5030 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2223,(R Z5837 u62 62),Z2223,Z2223⟩,⟨Z2897,(R Z7085 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4115 u15 15) u62 62) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1564,Z5179,Z1564,Z1564⟩,⟨Z2406,(R Z6190 u92 92),Z2406,Z2406⟩,⟨(R u121 Z3039 121),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3430,(R (R Z7659 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z4674,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z5448,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,(R (R Z6626 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R Z330 u103 103),Z3647,(R (R (R Z7839 u64 64) u110 110) u128 128),(R Z330 u103 103)⟩,⟨Z1182,(R (R Z4951 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2072,(R Z5700 u62 62),Z2072,Z2072⟩,⟨(R u117 Z2750 117),Z6876,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3826,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1358,(R (R Z5046 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u42 Z2243 42),Z5962,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2928 57),(R (R Z7133 u94 94) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z887,(R Z4248 u62 62),Z887,Z887⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5224 u103 103),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6294,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3102 u92 92),(R (R Z7440 u92 92) u110 110),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3501,(R Z7700 u92 92),(R u68 Z161 68)⟩,⟨Z1092,Z4718,Z1092,Z1092⟩,⟨Z1939,(R Z5504 u62 62),Z1939,Z1939⟩,⟨Z2689,(R Z6674 u110 110),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z367 68),Z3712,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),(R (R Z5736 u62 62) u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2786 117),Z6941,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z618,Z3862,Z618,Z618⟩,⟨(R Z1392 u92 92),Z5084,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2287,(R (R Z6028 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u121 Z2945 121),Z7221,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z917,Z4303,Z917,Z917⟩,⟨Z1712,(R Z5312 u62 62),Z1712,Z1712⟩,⟨(R Z2480 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3211,(R Z7479 u110 110),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R (R Z7527 u94 94) u110 110),(R u1 Z15 1)⟩,⟨Z969,Z4489,Z969,Z969⟩,⟨Z1805,(R Z5365 u103 103),Z1805,Z1805⟩,⟨Z2576,(R (R Z6446 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z202 65),Z3572,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u65 Z202 65)⟩,⟨Z1131,(R (R Z4918 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1981,(R Z5582 u62 62),Z1981,Z1981⟩,⟨Z2715,Z6759,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z427 65),Z3753,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,Z5819,Z2195,Z2195⟩,⟨(R u117 Z2845 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z758,(R (R Z4068 u15 15) u79 79),Z758,Z758⟩,⟨Z1473,Z5157,Z1473,Z1473⟩,⟨(R Z2345 u110 110),(R Z6126 u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3011 57),(R (R Z7292 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3386,(R (R Z7611 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4600,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5403,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,(R Z6524 u92 92),Z2613,Z2613⟩⟩,⟨⟨Z264,Z3598,(R Z7819 u110 110),Z264⟩,⟨Z1161,(R (R Z4936 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2044,Z5683,Z2044,Z2044⟩,⟨(R u117 Z2737 117),(R Z6839 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z517,Z3786,Z517,Z517⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5034 u15 15) u62 62) u79 79),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2228,(R Z5845 u62 62),Z2228,Z2228⟩,⟨(R Z2906 u128 128),Z7090,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4126,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1580 96),(R Z5185 u62 62),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2413,Z6214,Z2413,Z2413⟩,⟨Z3060,(R Z7401 u94 94),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3446,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z4683,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R Z5460 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2666,(R Z6638 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z339 4),Z3677,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u4 Z339 4)⟩,⟨Z1195,(R (R Z4958 u15 15) u79 79),Z1195,Z1195⟩,⟨(R Z2078 u103 103),Z5706,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2754 53),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3830,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1367,(R (R Z5051 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2252,Z5982,Z2252,Z2252⟩,⟨(R u121 Z2932 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z895,(R Z4272 u103 103),Z895,Z895⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5263 u103 103),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2455,(R Z6310 u94 94),Z2455,Z2455⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7461,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3530,(R Z7715 u92 92),(R u68 Z165 68)⟩,⟨Z1099,Z4728,Z1099,Z1099⟩,⟨Z1948,Z5524,Z1948,Z1948⟩,⟨Z2695,(R (R Z6686 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z377 68),Z3721,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2131 u106 106),(R (R Z5745 u62 62) u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2805,(R Z6972 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z631 78),Z3880,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1398,Z5090,Z1398,Z1398⟩,⟨(R Z2292 u106 106),Z6046,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2950 57),(R Z7241 u92 92),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z938,Z4350,Z938,Z938⟩,⟨Z1735,(R Z5325 u62 62),Z1735,Z1735⟩,⟨Z2498,Z6374,Z2498,Z2498⟩,⟨(R Z3235 u64 64),(R (R (R Z7485 u64 64) u110 110) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R (R Z7556 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4496,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1816 u103 103),(R Z5372 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2585,(R Z6478 u110 110),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3579,(R (R Z7781 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1137,(R (R Z4922 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1986,(R Z5586 u62 62),Z1986,Z1986⟩,⟨(R u53 Z2721 53),Z6801,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z436,Z3759,Z436,Z436⟩,⟨Z1291,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1291,Z1291⟩,⟨Z2210,Z5825,Z2210,Z2210⟩,⟨Z2878,(R Z7043 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4096 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1496 u94 94),Z5164,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2350,(R Z6154 u110 110),Z2350,Z2350⟩,⟨(R u57 Z3015 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3417,(R (R Z7626 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4637,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z5408,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,(R (R (R Z6532 u64 64) u92 92) u128 128),Z2635,Z2635⟩⟩,⟨⟨Z277,Z3613,(R Z7827 u110 110),Z277⟩,⟨Z1165,(R (R Z4943 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2053,Z5692,Z2053,Z2053⟩,⟨(R u117 Z2741 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z535,Z3795,Z535,Z535⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5038 u15 15) u79 79),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2235,Z5859,Z2235,Z2235⟩,⟨(R Z2910 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4175,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1586 96),Z5191,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2426 u15 15),Z6226,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3074 u64 64),Z7418,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3472,(R (R Z7688 u92 92) u94 94),(R u4 Z147 4)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5484,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2671,(R (R Z6649 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z346 4),Z3689,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R (R Z4962 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2082,(R (R Z5723 u62 62) u103 103),Z2082,Z2082⟩,⟨(R u53 Z2760 53),Z6902,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3839,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1384,(R (R Z5055 u15 15) u79 79),Z1384,Z1384⟩,⟨(R u42 Z2258 42),Z6002,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2936 121),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z903,Z4289,Z903,Z903⟩,⟨Z1680,Z5288,Z1680,Z1680⟩,⟨Z2461,Z6330,Z2461,Z2461⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7467 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3538,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u68 Z169 68)⟩,⟨Z1108,(R (R Z4904 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1954,(R Z5534 u103 103),Z1954,Z1954⟩,⟨Z2699,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z389 1),Z3727,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z4993 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2147 42),Z5789,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u53 Z2809 53),(R Z6998 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3884,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),Z5112,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2299,Z6074,Z2299,Z2299⟩,⟨(R u121 Z2973 121),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z945,Z4398,Z945,Z945⟩,⟨Z1761,Z5333,Z1761,Z1761⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6397 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R Z3258 u128 128),Z7507,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R (R Z7577 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z4506 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z5388 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,(R (R Z6491 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z219 65),Z3585,(R (R Z7796 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z4928 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2001,(R Z5662 u103 103),Z2001,Z2001⟩,⟨(R u53 Z2726 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3763,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1305,(R (R Z5026 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2219,Z5831,Z2219,Z2219⟩,⟨(R Z2883 u64 64),(R Z7071 u92 92),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4108 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1505,(R Z5170 u62 62),Z1505,Z1505⟩,⟨Z2401,(R (R Z6168 u64 64) u128 128),Z2401,Z2401⟩,⟨(R u121 Z3029 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨Z88,Z3424,(R Z7647 u94 94),Z88⟩,⟨(R u53 Z1041 53),Z4656,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5417 u62 62),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R Z303 u15 15),Z3635,(R Z7833 u110 110),(R Z303 u15 15)⟩,⟨Z1177,(R (R Z4947 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2067,(R Z5696 u62 62),Z2067,Z2067⟩,⟨(R u117 Z2745 117),Z6864,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3806,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1346,(R (R Z5042 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2239,(R Z5866 u62 62),Z2239,Z2239⟩,⟨(R u57 Z2920 57),(R (R Z7124 u92 92) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z859,Z4190,Z859,Z859⟩,⟨Z1594,(R Z5206 u62 62),Z1594,Z1594⟩,⟨Z2439,(R (R Z6232 u64 64) u128 128),Z2439,Z2439⟩,⟨Z3092,(R (R Z7433 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3491,(R (R Z7694 u92 92) u94 94),(R u4 Z156 4)⟩,⟨Z1087,(R Z4704 u62 62),Z1087,Z1087⟩,⟨Z1931,Z5496,Z1931,Z1931⟩,⟨Z2680,Z6666,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z353 4),Z3696,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1215,(R (R Z4967 u15 15) u79 79),Z1215,Z1215⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5728 u103 103),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2782 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3858,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1388 u92 92),Z5072,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2275,Z6018,Z2275,Z2275⟩,⟨(R u121 Z2941 121),Z7194,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z913,Z4296,Z913,Z913⟩,⟨(R u65 Z1698 65),(R Z5296 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,Z6340,Z2469,Z2469⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7475 u110 110),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3546,(R Z7733 u94 94),(R u68 Z173 68)⟩,⟨Z1121,(R (R Z4909 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1966,Z5556,Z1966,Z1966⟩,⟨Z2704,(R (R Z6710 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z401 1),Z3733,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),(R (R Z4998 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2157 42),Z5801,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u53 Z2819 53),(R Z7018 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3914,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,Z5130,Z1447,Z1447⟩,⟨Z2318,(R (R Z6098 u64 64) u128 128),Z2318,Z2318⟩,⟨(R u121 Z2979 121),Z7260,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z954,Z4409,Z954,Z954⟩,⟨Z1765,Z5354,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6406 u92 92),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3263,(R Z7517 u92 92),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R Z7523 u94 94),(R u1 Z12 1)⟩,⟨Z966,(R Z4416 u62 62),Z966,Z966⟩,⟨Z1788,Z5360,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6440,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3566,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u1 Z186 1)⟩,⟨(R Z1127 u94 94),(R (R Z4915 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1974 u110 110),(R Z5570 u62 62),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2710,(R (R Z6730 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z421 65),Z3741,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z5812 u62 62),Z2189,Z2189⟩,⟨(R u117 Z2834 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z4064 u15 15) u79 79),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1470,(R Z5140 u103 103),Z1470,Z1470⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨(R u57 Z3002 57),(R (R Z7286 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z7599,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R (R Z4547 u62 62) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5396,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z6506 u92 92),Z2609,Z2609⟩⟩,⟨⟨Z251,Z3594,(R Z7812 u110 110),Z251⟩,⟨Z1157,(R (R Z4933 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2038,(R Z5678 u62 62),Z2038,Z2038⟩,⟨(R u53 Z2732 53),(R Z6834 u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,Z3782,Z493,Z493⟩,⟨Z1322,(R (R Z5031 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2224,Z5838,Z2224,Z2224⟩,⟨Z2898,Z7086,Z2898,Z2898⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4116 u15 15) u62 62) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1566,(R Z5181 u62 62),Z1566,Z1566⟩,⟨Z2407,Z6206,Z2407,Z2407⟩,⟨(R u121 Z3040 121),(R (R Z7396 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3441,(R (R Z7666 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z4676,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z5450,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,(R (R Z6628 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3651,(R (R Z7841 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨Z1186,(R (R Z4952 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2073,Z5701,Z2073,Z2073⟩,⟨(R u117 Z2751 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3827,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1359,(R (R Z5047 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u42 Z2245 42),Z5966,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2929 57),(R Z7134 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z888,Z4254,Z888,Z888⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z5233 u62 62),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6298,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7442 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3503,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u68 Z162 68)⟩,⟨Z1093,Z4720,Z1093,Z1093⟩,⟨Z1942,(R Z5506 u62 62),Z1942,Z1942⟩,⟨Z2690,Z6678,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z371 68),Z3713,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1222 96),(R (R Z4973 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),(R Z5737 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2787 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,⟨Z1393,Z5085,Z1393,Z1393⟩,⟨(R Z2289 u106 106),Z6030,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2946,(R (R Z7226 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z922,Z4312,Z922,Z922⟩,⟨Z1718,Z5315,Z1718,Z1718⟩,⟨Z2485,Z6350,Z2485,Z2485⟩,⟨(R Z3232 u64 64),Z7480,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R Z7528 u94 94),(R u1 Z17 1)⟩,⟨Z970,Z4490,Z970,Z970⟩,⟨(R Z1813 u103 103),(R Z5366 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2577,(R (R Z6447 u64 64) u128 128),Z2577,Z2577⟩⟩,⟨⟨(R u65 Z206 65),Z3574,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u65 Z206 65)⟩,⟨Z1132,(R (R (R Z4919 u15 15) u62 62) u79 79),Z1132,Z1132⟩,⟨Z1982,Z5583,Z1982,Z1982⟩,⟨Z2716,(R (R Z6763 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z428 65),Z3754,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z5821 u62 62),Z2196,Z2196⟩,⟨(R u117 Z2847 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4076 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1485,Z5159,Z1485,Z1485⟩,⟨(R Z2346 u110 110),(R Z6130 u94 94),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3012 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3412,(R (R Z7617 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4604,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z5404,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2622,(R Z6526 u92 92),Z2622,Z2622⟩⟩,⟨⟨(R u78 Z268 78),Z3599,Z7821,(R u78 Z268 78)⟩,⟨Z1162,(R (R Z4937 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2047,Z5684,Z2047,Z2047⟩,⟨(R u117 Z2738 117),(R Z6843 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3787,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5035 u15 15) u79 79),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2230,(R Z5852 u62 62),Z2230,Z2230⟩,⟨(R Z2907 u128 128),(R Z7091 u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4142,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 Z1581 96),Z5186,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2415,(R Z6218 u110 110),Z2415,Z2415⟩,⟨Z3061,(R (R Z7410 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3469,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z4685 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R (R Z5462 u62 62) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z6642,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z340 4),Z3683,(R (R Z7847 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R (R Z4959 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2079 u103 103),(R Z5707 u62 62),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2756 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3833,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1378,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1378,Z1378⟩,⟨(R u42 Z2253 42),(R Z5986 u92 92),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2933 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z897,Z4280,Z897,Z897⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5265 u103 103),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2456,Z6318,Z2456,Z2456⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7462,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3531,(R (R (R Z7717 u64 64) u92 92) u128 128),(R u68 Z166 68)⟩,⟨Z1101,(R Z4730 u62 62),Z1101,Z1101⟩,⟨Z1949,Z5526,Z1949,Z1949⟩,⟨Z2696,(R Z6690 u110 110),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z378 68),Z3722,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1231,(R (R (R Z4977 u15 15) u62 62) u79 79),Z1231,Z1231⟩,⟨(R u42 Z2138 42),(R (R Z5748 u62 62) u103 103),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2806,Z6976,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z632 78),Z3881,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1403,(R Z5100 u62 62),Z1403,Z1403⟩,⟨Z2293,Z6050,Z2293,Z2293⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7242 u92 92),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z940,Z4352,Z940,Z940⟩,⟨Z1744,Z5328,Z1744,Z1744⟩,⟨(R (R Z2501 u110 110) u128 128),Z6382,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3237,(R (R Z7487 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R (R Z7560 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4501,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1817 u103 103),Z5382,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2598,Z6484,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z213 65),Z3581,(R (R Z7786 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1141,(R (R Z4923 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1990,(R Z5657 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2722 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3760,Z440,Z440⟩,⟨Z1299,(R (R Z5021 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,⟨(R Z2880 u64 64),(R (R Z7052 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4100 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1497 u94 94),Z5166,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u42 Z2353 42),Z6160,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u121 Z3026 121),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3418,(R (R Z7631 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4642 u62 62),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1857 68),(R Z5410 u62 62),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,(R (R Z6554 u94 94) u110 110),Z2639,Z2639⟩⟩,⟨⟨Z281,Z3620,(R (R (R Z7829 u64 64) u110 110) u128 128),Z281⟩,⟨Z1169,(R (R Z4944 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2054,Z5693,Z2054,Z2054⟩,⟨(R u117 Z2742 117),Z6858,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3801,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1341,(R (R Z5039 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2236,(R Z5860 u62 62),Z2236,Z2236⟩,⟨(R Z2911 u128 128),(R (R Z7118 u92 92) u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4177,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1588 96),(R Z5192 u62 62),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2428,(R (R Z6229 u64 64) u128 128),Z2428,Z2428⟩,⟨(R Z3075 u64 64),Z7421,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3475,(R (R Z7690 u92 92) u94 94),(R u4 Z152 4)⟩,⟨Z1077,Z4700,Z1077,Z1077⟩,⟨(R u117 Z1917 117),Z5487,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2677,(R (R Z6650 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z347 4),Z3690,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,(R (R Z4963 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2083,(R Z5724 u103 103),Z2083,Z2083⟩,⟨(R u53 Z2763 53),Z6904,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3840,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1385,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1385,Z1385⟩,⟨Z2267,Z6006,Z2267,Z2267⟩,⟨(R u121 Z2937 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z905,Z4290,Z905,Z905⟩,⟨(R u65 Z1689 65),Z5289,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,(R Z6333 u110 110),Z2463,Z2463⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7472,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3539,(R (R (R (R Z7729 u64 64) u92 92) u110 110) u128 128),(R u68 Z170 68)⟩,⟨Z1114,(R (R Z4905 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1957,(R Z5538 u103 103),Z1957,Z1957⟩,⟨Z2700,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z392 1),Z3729,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R Z4994 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2149 42),(R Z5794 u62 62),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u53 Z2810 53),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3885,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1418,(R Z5113 u62 62),Z1418,Z1418⟩,⟨Z2302,Z6082,Z2302,Z2302⟩,⟨(R u121 Z2974 121),(R (R Z7253 u94 94) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z948,Z4400,Z948,Z948⟩,⟨(R Z1762 u106 106),Z5334,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3259 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,(R Z7582 u92 92),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z4508 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5389,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,(R (R Z6492 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨Z225,Z3586,Z7797,Z225⟩,⟨Z1152,(R (R Z4929 u15 15) u79 79),Z1152,Z1152⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨(R u53 Z2727 53),(R Z6819 u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3775,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1310,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1310,Z1310⟩,⟨Z2220,(R Z5833 u62 62),Z2220,Z2220⟩,⟨Z2891,(R Z7072 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4112 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5171,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2402,Z6174,Z2402,Z2402⟩,⟨(R u121 Z3036 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3425,(R (R Z7648 u94 94) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4665 u62 62),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),Z5427,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,(R (R Z6600 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z304,Z3641,Z7834,Z304⟩,⟨Z1178,(R (R Z4948 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2068,Z5697,Z2068,Z2068⟩,⟨(R u117 Z2747 117),Z6867,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3808,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1347,(R (R Z5043 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2240,(R Z5869 u62 62),Z2240,Z2240⟩,⟨(R u57 Z2921 57),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z864,Z4244,Z864,Z864⟩,⟨Z1597,(R Z5211 u103 103),Z1597,Z1597⟩,⟨(R Z2448 u103 103),Z6266,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3099 u128 128),(R (R Z7434 u92 92) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3493,(R (R Z7695 u92 92) u94 94),(R u4 Z157 4)⟩,⟨Z1088,(R Z4714 u62 62),Z1088,Z1088⟩,⟨Z1933,Z5498,Z1933,Z1933⟩,⟨Z2681,(R (R Z6669 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z361 68),Z3707,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5729 u103 103),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u117 Z2783 117),Z6933,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3859,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1389 u92 92),Z5073,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2276,Z6020,Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7197,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z914,Z4298,Z914,Z914⟩,⟨(R u65 Z1700 65),(R Z5301 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6342,Z2472,Z2472⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7476,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3547,(R Z7735 u94 94),(R u68 Z174 68)⟩,⟨(R Z1123 u94 94),(R (R (R Z4910 u15 15) u79 79) u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,Z5560,Z1969,Z1969⟩,⟨Z2705,(R Z6721 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z402 1),Z3735,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),(R (R Z4999 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2159 42),(R Z5805 u62 62),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u53 Z2820 53),Z7020,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3962,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1448,Z5134,Z1448,Z1448⟩,⟨Z2319,(R (R Z6100 u64 64) u128 128),Z2319,Z2319⟩,⟨(R u121 Z2981 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z956,Z4410,Z956,Z956⟩,⟨Z1770,Z5355,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6418,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3317,(R (R Z7518 u92 92) u110 110),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3331,(R Z7525 u94 94),(R u1 Z13 1)⟩,⟨Z967,(R Z4472 u103 103),Z967,Z967⟩,⟨Z1789,(R Z5361 u62 62),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3568,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u1 Z192 1)⟩,⟨(R Z1128 u94 94),(R (R Z4916 u15 15) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1975 u110 110),Z5573,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2713,(R Z6738 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z422 65),Z3743,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2193,Z5813,Z2193,Z2193⟩,⟨(R u117 Z2836 117),(R Z7031 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4065 u15 15) u79 79),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1471,(R (R Z5146 u62 62) u103 103),Z1471,Z1471⟩,⟨(R Z2342 u110 110),Z6118,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3003 57),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,Z7600,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z4548 u62 62) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5399,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,(R (R Z6517 u92 92) u110 110),Z2610,Z2610⟩⟩,⟨⟨(R Z254 u14 14),Z3595,(R (R (R Z7814 u64 64) u110 110) u128 128),(R Z254 u14 14)⟩,⟨Z1158,(R (R Z4934 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2039,Z5679,Z2039,Z2039⟩,⟨(R u53 Z2735 53),(R (R Z6835 u92 92) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3783,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1334,(R (R Z5032 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2225,Z5839,Z2225,Z2225⟩,⟨Z2901,Z7087,Z2901,Z2901⟩⟩,⟨⟨Z811,(R (R Z4118 u15 15) u79 79),Z811,Z811⟩,⟨Z1568,Z5182,Z1568,Z1568⟩,⟨Z2409,Z6210,Z2409,Z2409⟩,⟨(R u121 Z3041 121),(R (R Z7397 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3443,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4680,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5453,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2663,Z6630,Z2663,Z2663⟩⟩,⟨⟨Z334,Z3671,(R (R Z7842 u64 64) u128 128),Z334⟩,⟨Z1189,(R (R Z4954 u15 15) u79 79),Z1189,Z1189⟩,⟨Z2076,(R Z5703 u62 62),Z2076,Z2076⟩,⟨(R u117 Z2752 117),(R Z6878 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3828,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1363,(R (R Z5048 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨(R u121 Z2930 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z890,Z4266,Z890,Z890⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5250,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6302,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7443 u64 64) u92 92) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3505,(R (R (R Z7711 u64 64) u92 92) u128 128),(R u68 Z163 68)⟩,⟨Z1096,(R Z4724 u62 62),Z1096,Z1096⟩,⟨Z1944,(R Z5508 u62 62),Z1944,Z1944⟩,⟨Z2693,Z6682,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z372 68),Z3718,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1223 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),(R (R Z5741 u62 62) u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2788 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3868,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1396,(R Z5086 u62 62),Z1396,Z1396⟩,⟨(R Z2290 u106 106),Z6034,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2948 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z926,(R Z4328 u103 103),Z926,Z926⟩,⟨(R u42 Z1720 42),Z5319,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2487,(R Z6358 u92 92),Z2487,Z2487⟩,⟨(R Z3233 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4491,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1814 u103 103),(R Z5369 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2581,(R (R Z6448 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3575,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u65 Z207 65)⟩,⟨Z1134,(R (R Z4920 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1984,(R Z5584 u62 62),Z1984,Z1984⟩,⟨Z2717,(R (R Z6778 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z430 65),Z3756,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1288,Z1288⟩,⟨Z2198,Z5822,Z2198,Z2198⟩,⟨(R Z2857 u103 103),Z7038,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4080 u15 15) u79 79) u103 103),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1487,Z5161,Z1487,Z1487⟩,⟨Z2347,Z6142,Z2347,Z2347⟩,⟨(R u57 Z3013 57),(R (R Z7319 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3413,Z7618,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1018 u92 92),Z4608,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u68 Z1851 68),(R Z5406 u62 62),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,(R (R (R Z6529 u64 64) u92 92) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z269 78),Z3601,(R (R Z7822 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1163,(R (R Z4938 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2051,(R Z5685 u62 62),Z2051,Z2051⟩,⟨(R u117 Z2739 117),(R (R Z6844 u94 94) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z523,Z3789,Z523,Z523⟩,⟨(R Z1338 u92 92),(R (R Z5036 u15 15) u79 79),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2233,(R Z5855 u62 62),Z2233,Z2233⟩,⟨Z2908,(R (R Z7094 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z833,Z4165,Z833,Z833⟩,⟨(R u96 Z1583 96),(R Z5188 u62 62),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2418,Z6222,Z2418,Z2418⟩,⟨Z3072,(R Z7412 u92 92),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3470,(R (R Z7686 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z4688 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),Z5478,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z6644,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z341 4),Z3684,(R (R Z7848 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1205,(R (R Z4960 u15 15) u79 79),Z1205,Z1205⟩,⟨(R Z2080 u103 103),(R Z5717 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2757 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3835,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1379,(R (R Z5053 u15 15) u79 79),Z1379,Z1379⟩,⟨(R u42 Z2254 42),(R Z5990 u94 94),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2934 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z899,Z4286,Z899,Z899⟩,⟨Z1659,(R (R Z5266 u62 62) u103 103),Z1659,Z1659⟩,⟨Z2458,Z6322,Z2458,Z2458⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7463,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3534,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u68 Z167 68)⟩,⟨Z1103,(R Z4731 u62 62),Z1103,Z1103⟩,⟨Z1950,Z5528,Z1950,Z1950⟩,⟨Z2697,(R Z6694 u110 110),Z2697,Z2697⟩⟩,⟨⟨(R u68 Z379 68),Z3725,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R (R Z4978 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u42 Z2140 42),(R (R Z5750 u62 62) u103 103),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u53 Z2807 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3882,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨(R Z2294 u106 106),Z6054,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2955 57),(R Z7243 u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z941,(R Z4364 u62 62),Z941,Z941⟩,⟨Z1750,Z5331,Z1750,Z1750⟩,⟨(R Z2502 u110 110),(R Z6386 u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3256,(R (R Z7488 u64 64) u128 128),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R (R (R Z7563 u64 64) u110 110) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4502,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5384,Z1818,Z1818⟩,⟨Z2599,Z6486,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z214 65),Z3582,(R (R Z7790 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z4925 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1995,(R Z5660 u103 103),Z1995,Z1995⟩,⟨(R u53 Z2724 53),(R Z6808 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u42 Z450 42),Z3761,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1300,(R (R Z5022 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2213,Z5828,Z2213,Z2213⟩,⟨(R Z2881 u64 64),(R (R Z7067 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4101 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1498 u94 94),Z5168,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u42 Z2359 42),Z6162,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 Z3027 121),(R (R Z7358 u94 94) u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3420,(R (R Z7632 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4644 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R Z5413 u62 62),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2645,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z291,Z3629,(R (R Z7831 u64 64) u128 128),Z291⟩,⟨Z1172,(R (R Z4945 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2055,Z5694,Z2055,Z2055⟩,⟨(R u117 Z2743 117),Z6861,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3803,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1342,(R (R (R Z5040 u15 15) u62 62) u79 79),Z1342,Z1342⟩,⟨Z2237,Z5861,Z2237,Z2237⟩,⟨(R u57 Z2916 57),(R Z7119 u92 92),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4182 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,Z5196,Z1590,Z1590⟩,⟨Z2430,(R (R Z6230 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3076,(R (R Z7422 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3477,(R (R Z7691 u92 92) u94 94),(R u4 Z153 4)⟩,⟨Z1079,(R Z4701 u62 62),Z1079,Z1079⟩,⟨(R Z1919 u103 103),(R Z5492 u62 62),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2678,Z6654,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z351 4),Z3691,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,(R (R (R Z4964 u15 15) u62 62) u79 79),Z1212,Z1212⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5725 u103 103),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2780 117),Z6910,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3841,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1386,Z5057,Z1386,Z1386⟩,⟨Z2273,Z6010,Z2273,Z2273⟩,⟨(R u121 Z2938 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z908,Z4291,Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5290 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,(R Z6334 u110 110),Z2465,Z2465⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7473 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3540,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u68 Z171 68)⟩,⟨Z1115,(R (R Z4906 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1962,(R (R Z5540 u62 62) u103 103),Z1962,Z1962⟩,⟨Z2701,(R (R Z6706 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z395 1),Z3730,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R Z4995 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2151 42),Z5795,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2817 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3886,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1419 u32 32),Z5114,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2304,(R Z6086 u110 110),Z2304,Z2304⟩,⟨(R u121 Z2976 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z950,Z4405,Z950,Z950⟩,⟨(R Z1763 u106 106),Z5336,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6399 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R Z3260 u128 128),(R Z7513 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3375,(R (R (R Z7587 u64 64) u92 92) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4509,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5391,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,(R (R Z6494 u92 92) u94 94),Z2606,Z2606⟩⟩,⟨⟨Z228,Z3589,Z7801,Z228⟩,⟨Z1153,(R (R Z4930 u15 15) u79 79),Z1153,Z1153⟩,⟨Z2031,Z5675,Z2031,Z2031⟩,⟨(R u53 Z2728 53),Z6824,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3776,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1311,(R (R Z5028 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2221,Z5834,Z2221,Z2221⟩,⟨Z2892,Z7076,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4113 u15 15) u62 62) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5176 u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2403,Z6178,Z2403,Z2403⟩,⟨(R u121 Z3037 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3427,(R Z7649 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4668 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),(R Z5429 u62 62),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,Z6602,Z2659,Z2659⟩⟩,⟨⟨(R Z328 u79 79),Z3642,(R (R Z7836 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1179,(R (R Z4949 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2070,Z5698,Z2070,Z2070⟩,⟨(R u117 Z2748 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z546,Z3809,Z546,Z546⟩,⟨Z1348,(R (R Z5044 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨(R u57 Z2926 57),(R Z7128 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z882,(R Z4246 u62 62),Z882,Z882⟩,⟨(R Z1605 u79 79),(R Z5220 u62 62),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6274,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7436 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3495,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u4 Z158 4)⟩,⟨Z1090,(R Z4715 u62 62),Z1090,Z1090⟩,⟨Z1935,Z5500,Z1935,Z1935⟩,⟨Z2683,(R (R Z6670 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z365 68),Z3708,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),(R (R Z5730 u62 62) u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2784 117),Z6934,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3860,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1390 u92 92),Z5074,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2278,Z6022,Z2278,Z2278⟩,⟨(R u121 Z2943 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z915,Z4301,Z915,Z915⟩,⟨(R u65 Z1703 65),(R Z5305 u62 62),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),(R (R Z6345 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7477,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3548,(R Z7739 u94 94),Z175⟩,⟨(R Z1124 u94 94),(R (R Z4912 u15 15) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1971 u110 110),Z5562,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2706,Z6723,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z404 1),Z3737,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z5000 u15 15) u62 62) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2160 42),Z5806,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u53 Z2821 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z3963,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1450,(R Z5136 u62 62),Z1450,Z1450⟩,⟨Z2320,Z6102,Z2320,Z2320⟩,⟨(R Z2998 u106 106),(R (R Z7271 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z958,(R Z4413 u62 62),Z958,Z958⟩,⟨Z1773,Z5356,Z1773,Z1773⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6429,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3319,(R Z7520 u92 92),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32495 ok32495)
