import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s17130 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1022418279878557708) (lf 90117) (lf 90117)) (node (lf 12550824099) (lf 122058139205688) (lf 12550824099) (lf 12550824099)) (lf 9150666052578913616040) (lf 3506557)) (node (node (lf 1417357) (lf 1022431476434206768) (lf 1417357) (lf 1417357)) (lf 1630279) (lf 974899) (lf 125353386082382)) (node (node (lf 12550627475) (lf 999917874062229518) (lf 12550627475) (lf 12550627475)) (lf 1794259) (lf 9408965512754617893054) (lf 8265105209906579554348)) (node (node (lf 12416524455) (lf 122055857766422) (lf 12416524455) (lf 12416524455)) (lf 1144037465621479638) (lf 3359035) (lf 8855419042361449857082))) (node (node (node (lf 106501) (lf 124805307432980) (lf 106501) (lf 106501)) (node (lf 11511308765289750265880) (lf 122059750883408) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1958091) (lf 1008900883457245228)) (node (node (lf 3288604689) (lf 1022435875957178438) (lf 3288604689) (lf 3288604689)) (lf 14564270279) (lf 8121147495) (lf 1026940570868416602)) (node (node (lf 157232310468630) (lf 828759092217905172) (lf 157232310468630) (lf 157232310468630)) (lf 12618104419557713788998) (lf 3162371) (lf 9298185928430976794668)) (node (node (lf 12550774955) (lf 6494001599448057430048) (lf 12550774955) (lf 12550774955)) (lf 15101321433) (lf 3342673) (lf 1135032458745249870))) (node (node (node (lf 335897) (lf 1022431474689376278) (lf 335897) (lf 335897)) (node (lf 1126002723126591642) (lf 127558247841884) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1941733) (lf 981880385204600878)) (node (node (lf 12013723795) (lf 8560081960708442816524) (lf 12013723795) (lf 12013723795)) (lf 14027366541) (lf 66527500640313) (lf 1144037459715145824)) (node (node (lf 1351717) (lf 6493974572352735019030) (lf 1351717) (lf 1351717)) (lf 9076798001593970114710) (lf 3211535) (lf 1135002771931119662)) (node (node (lf 1062946280693858444) (lf 104464342810656) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 107598678076771388835266596) (lf 3375457) (lf 9150666044325327929434))) (node (node (node (lf 1812045835) (lf 1022425977802244128) (lf 1812045835) (lf 1812045835)) (lf 1450145) (lf 17114718383) (lf 102263641718842)) (node (node (lf 1677910037) (lf 999890386271125518) (lf 1677910037) (lf 1677910037)) (lf 62128917192777) (lf 2072701) (lf 1144046255808168048)) (node (node (lf 1035920284480454790) (lf 999900282412793878) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 50033349713947) (lf 3260709) (lf 138546787237942)) (node (node (lf 11215841098488869093392) (lf 8560081975002093977638) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 66527500755045) (lf 3424627) (lf 9372026978707803340900)))) (node (node (node (node (lf 286731) (lf 1044959917515800588) (lf 286731) (lf 286731)) (node (lf 1507506) (lf 7674737348549831868472) (lf 1507506) (lf 1507506)) (lf 892971) (lf 3408255)) (node (node (lf 783705509597364358) (lf 1022425979412856888) (lf 783705509597364358) (lf 783705509597364358)) (lf 963880284776317062) (lf 2023635) (lf 138547525812302)) (node (node (lf 14698373275) (lf 792716001010696212) (lf 14698373275) (lf 14698373275)) (lf 14430134467) (lf 17114800369) (lf 8265123224305089069100)) (node (node (lf 15637749925) (lf 999887088541499418) (lf 15637749925) (lf 15637749925)) (lf 139653010940118) (lf 3506491) (lf 8486529196882861523002))) (node (node (node (lf 1155205) (lf 124806918242324) (lf 1155205) (lf 1155205)) (node (lf 2039993) (lf 127556100358236) (lf 2039993) (lf 2039993)) (lf 1663147) (lf 1026915279751708679)) (node (node (lf 10805715087) (lf 124808529150032) (lf 10805715087) (lf 10805715087)) (lf 15638012101) (lf 8523800663) (lf 1080983766396960858)) (node (node (lf 6509830169) (lf 104465953128468) (lf 6509830169) (lf 6509830169)) (lf 122610110882003) (lf 3514795) (lf 9298239971626505338924)) (node (node (lf 12550758539) (lf 8560036935707285307424) (lf 12550758539) (lf 12550758539)) (lf 15101272225) (lf 3490135) (lf 8855419057754612645974))) (node (node (node (lf 1384583) (lf 1044959918186889238) (lf 1384583) (lf 1384583)) (lf 17114325179) (lf 8523751535) (lf 1035923580867362862)) (node (node (lf 945853788618670227) (lf 855766402102116366) (lf 945853788618670227) (lf 945853788618670227)) (lf 129756332376204) (lf 16712016089) (lf 1135032459483644004)) (node (node (lf 15369281699) (lf 7674566193072293806102) (lf 15369281699) (lf 15369281699)) (lf 12691792317210438467608) (lf 3227925) (lf 9298140893534214635566)) (node (node (lf 11142328842320922066958) (lf 891800693324169248) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1062975421309026468) (lf 3514795) (lf 8855464099248444571744))) (node (node (node (lf 10403045515) (lf 1044959918857977888) (lf 10403045515) (lf 10403045515)) (lf 13356277955) (lf 13577312605488510992432) (lf 1026922978682372154)) (node (node (lf 3825410069) (lf 999895883829346318) (lf 3825410069) (lf 3825410069)) (lf 16174948553) (lf 14020088513050675216444) (lf 8412499018511429255212)) (node (node (lf 2751782949) (lf 936853186164686870) (lf 2751782949) (lf 2751782949)) (lf 104576584816600607743361050) (lf 3457327) (lf 1117015860944044086)) (node (node (lf 132503030849709) (lf 1044939578295517222) (lf 132503030849709) (lf 132503030849709)) (lf 66527500738633) (lf 3408249) (lf 9298276032309361573990)))) (node (node (node (node (lf 1138823) (lf 1022425976594284558) (lf 1138823) (lf 1138823)) (node (lf 11437512781245968695334) (lf 108864402407484) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 811051) (lf 3539327)) (node (node (lf 1187857) (lf 124807857881148) (lf 1187857) (lf 1187857)) (lf 5436416071) (lf 1859763) (lf 1026938371845161046)) (node (node (lf 1310874) (lf 122055857192980) (lf 1310874) (lf 1310874)) (lf 14497235140) (lf 16980582641) (lf 8412724198492798189612)) (node (node (lf 1400875) (lf 855785094605373466) (lf 1400875) (lf 1400875)) (lf 53332555800609) (lf 3547567) (lf 9298194943326812946490))) (node (node (node (lf 122887) (lf 15234465812) (lf 122887) (lf 122887)) (node (lf 11585104750433446281242) (lf 999917877820325958) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 8389533805) (lf 1080958476085460999)) (node (node (lf 14026940557) (lf 127558583386204) (lf 14026940557) (lf 14026940557)) (lf 1663051) (lf 7986667575) (lf 1144034161180262490)) (node (node (lf 15100813465) (lf 14899724308) (lf 15100813465) (lf 15100813465)) (lf 135804250415303) (lf 3260681) (lf 8043618181331607306286)) (node (node (lf 26941055082509) (lf 792721501521838112) (lf 26941055082509) (lf 26941055082509)) (lf 843875) (lf 3359067) (lf 9298239994716249522262))) (node (node (node (lf 1253521) (lf 1022431474957811738) (lf 1253521) (lf 1253521)) (lf 12819308705) (lf 7449927727) (lf 9060335670)) (node (node (lf 1237015) (lf 7305604285601620901902) (lf 1237015) (lf 1237015)) (lf 12322920481182758551622) (lf 1024123) (lf 1135033558995271782)) (node (node (lf 8412490009117514285188) (lf 747680005542428694) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15101272265) (lf 3440927) (lf 9298167915131978907694)) (node (node (lf 7010555477762724118670) (lf 999913477223612448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 108203214782563297027211302) (lf 3457383) (lf 9150666047623862812768))) (node (node (node (lf 9887652990688889487364) (lf 1022413883576811558) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1613893) (lf 132506789224625) (lf 1035930177937129530)) (node (node (lf 5973155865) (lf 8560117990604973473806) (lf 5973155865) (lf 5973155865)) (lf 1080987069898621072) (lf 1720444884832141422) (lf 8412553061706957799468)) (node (node (lf 3288670245) (lf 1044939577221775382) (lf 3288670245) (lf 3288670245)) (lf 1126021967331868826) (lf 3424567) (lf 1135039055815114806)) (node (node (lf 16174686381) (lf 8560118009296671146032) (lf 16174686381) (lf 16174686381)) (lf 132506789404901) (lf 3506553) (lf 1022395190134030348)))) (node (node (node (node (lf 1597579) (lf 124809469083662) (lf 1597579) (lf 1597579)) (node (lf 1515577) (lf 122060286918716) (lf 1515577) (lf 1515577)) (lf 1941731) (lf 94567060127788)) (node (node (lf 5435957263) (lf 14899724387) (lf 5435957263) (lf 5435957263)) (lf 5973352521) (lf 8121131109) (lf 1135024762902249558)) (node (node (lf 2214813719) (lf 936836688792256532) (lf 2214813719) (lf 2214813719)) (lf 1769668) (lf 2040049) (lf 9298167914032467279916)) (node (node (lf 3959775267) (lf 972881983452151834) (lf 3959775267) (lf 3959775267)) (lf 1585320401323098144) (lf 3440975) (lf 9372026955618059157562))) (node (node (node (lf 1171591) (lf 1022413882503069718) (lf 1171591) (lf 1171591)) (node (lf 105015911276699) (lf 122059750080592) (lf 105015911276699) (lf 105015911276699)) (lf 16175177957) (lf 1135001673158066220)) (node (node (lf 1204243) (lf 6124994649384040972300) (lf 1204243) (lf 1204243)) (lf 1663115) (lf 17114783959) (lf 1080987064931844192)) (node (node (lf 2617548835) (lf 127550328897556) (lf 2617548835) (lf 2617548835)) (lf 9076798002144061571270) (lf 3195149) (lf 9150422825756193669166)) (node (node (lf 1062946280693907620) (lf 8560118000500578123808) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1859747) (lf 3490139) (lf 9298167939321234718810))) (node (node (node (lf 1646745) (lf 1022408385615937568) (lf 1646745) (lf 1646745)) (lf 1564833) (lf 16175194343) (lf 131950321729590)) (node (node (lf 963853893275631750) (lf 7674566188674247294990) (lf 963853893275631750) (lf 963853893275631750)) (lf 1712209) (lf 2072827) (lf 1135039055815114757)) (node (node (lf 88859811084653856798556166) (lf 855780696290361366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16711884953) (lf 3244321) (lf 9298239972726016966702)) (node (node (lf 8781505959783715618958) (lf 122056528855072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9076843046387410583718) (lf 3375473) (lf 9372063005305799114848))) (node (node (node (lf 11610988683) (lf 1044959919260631078) (lf 11610988683) (lf 11610988683)) (lf 15369543875) (lf 958563) (lf 1144016568994218042)) (node (node (lf 14563942553) (lf 7674737325460087685134) (lf 14563942553) (lf 14563942553)) (lf 5839151123) (lf 1720444884832141422) (lf 1008900880974069804)) (node (node (lf 7046832169) (lf 999913476552523798) (lf 7046832169) (lf 7046832169)) (lf 68725987057755) (lf 3211577) (lf 1080966172667134010)) (node (node (lf 3959840803) (lf 936845485690978352) (lf 3959840803) (lf 3959840803)) (lf 9150666052579048063144) (lf 3391869) (lf 1022405085738827788))))) (node (node (node (node (node (lf 90119) (lf 124803965485068) (lf 90119) (lf 90119)) (node (lf 12550824083) (lf 936853188446388280) (lf 12550824083) (lf 12550824083)) (lf 909421) (lf 3539325)) (node (node (lf 1171471) (lf 124806381666352) (lf 1171471) (lf 1171471)) (lf 56630687948871) (lf 811091) (lf 126452897726542)) (node (node (lf 14698111123) (lf 122055320895502) (lf 14698111123) (lf 14698111123)) (lf 1728707) (lf 17114833145) (lf 8412679162496524402732)) (node (node (lf 15637749927) (lf 1044957169407819798) (lf 15637749927) (lf 15637749927)) (lf 123160269373654) (lf 3391803) (lf 8486511182484352008250))) (node (node (node (lf 172037) (lf 124805575901204) (lf 172037) (lf 172037)) (node (lf 1405189058262794264) (lf 1044949475510779984) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1958059) (lf 1008900880973791239)) (node (node (lf 5436088337) (lf 124807858061382) (lf 5436088337) (lf 5436088337)) (lf 15638012103) (lf 8121147479) (lf 1035947770123173978)) (node (node (lf 157232310468622) (lf 936845484885409812) (lf 157232310468622) (lf 157232310468622)) (lf 12618104419557713788950) (lf 3195139) (lf 9371972904725949218860)) (node (node (lf 11611234443) (lf 7674593220167616217120) (lf 11611234443) (lf 11611234443)) (lf 123710025179297) (lf 3408215) (lf 1135033558256894030))) (node (node (node (lf 79791760605869320014184452) (lf 1130517865746268182) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 68723570860077) (lf 15906676909) (lf 981880385338818606)) (node (node (lf 14161207443) (lf 792711602964168718) (lf 14161207443) (lf 14161207443)) (lf 129756332376260) (lf 13872496543863466164312) (lf 1035953267681312868)) (node (node (lf 10773096719422698307588) (lf 6789122477532624715798) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1777753) (lf 3244303) (lf 8265123225404600696878)) (node (node (lf 1433647) (lf 122058542678048) (lf 1433647) (lf 1433647)) (lf 128108474179749) (lf 3408225) (lf 9298239996915272777818))) (node (node (node (lf 1812062219) (lf 1022431475360464928) (lf 1812062219) (lf 1812062219)) (lf 104465954111648) (lf 1974385) (lf 963872583899070522)) (node (node (lf 2214797335) (lf 855780695753490446) (lf 2214797335) (lf 2214797335)) (lf 12396716465226540187664) (lf 68726792364093) (lf 1135043454599921784)) (node (node (lf 1035923583082487942) (lf 8560117995003019984918) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12765696388745191374922) (lf 3227943) (lf 1080981565829988406)) (node (node (lf 11216124826914795094032) (lf 8560118003799113007142) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 57731273498665) (lf 3506547) (lf 9298276031209849946212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 124804099375118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1458340) (lf 8560226100085774745656) (lf 1458340) (lf 1458340)) (lf 909411) (lf 3441023)) (node (node (lf 79174434898054) (lf 1022431476971077688) (lf 79174434898054) (lf 79174434898054)) (lf 1035937878814244998) (lf 2023603) (lf 139647037456462)) (node (node (lf 981886983751221386) (lf 828744798566531092) (lf 981886983751221386) (lf 981886983751221386)) (lf 14430134419) (lf 2089209) (lf 8412697176895033917484)) (node (node (lf 12416589993) (lf 999890387076431898) (lf 12416589993) (lf 12416589993)) (lf 139652943790294) (lf 3522875) (lf 8855464078357723643962))) (node (node (node (lf 1351813) (lf 15235268628) (lf 1351813) (lf 1351813)) (node (lf 16711622809) (lf 7969930297422576746566) (lf 16711622809) (lf 16711622809)) (lf 9224444023323630321834) (lf 1026915282100977708)) (node (node (lf 11879456911) (lf 124809469624400) (lf 11879456911) (lf 11879456911)) (lf 14564335817) (lf 8523800631) (lf 1117012563415990362)) (node (node (lf 6509830161) (lf 936849882931986452) (lf 6509830161) (lf 6509830161)) (lf 122610110881991) (lf 3383707) (lf 9372026947921477763116)) (node (node (lf 6862972516324592599178) (lf 855780696961450016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15101206689) (lf 3539287) (lf 8855446079352376918102))) (node (node (node (lf 1646727) (lf 1022405086678351898) (lf 1646727) (lf 1646727)) (lf 17114325167) (lf 7584211023) (lf 1080959577141149742)) (node (node (lf 1243006692703223812) (lf 7305586271203111387150) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 129755929673868) (lf 16712016057) (lf 1144039658738401380)) (node (node (lf 11611218085) (lf 720658409925640214) (lf 11611218085) (lf 11611218085)) (lf 15101272279) (lf 3277077) (lf 8486511175887282241582)) (node (node (lf 97318524477583) (lf 999907979665391648) (lf 97318524477583) (lf 97318524477583)) (lf 57731273252903) (lf 3457381) (lf 9150612004428334268512))) (node (node (node (lf 11476885643) (lf 1022408385884373028) (lf 11476885643) (lf 11476885643)) (lf 13624729795) (lf 13577312605488510795824) (lf 1035930175722176517)) (node (node (lf 5972893717) (lf 8560081961807954444302) (lf 5972893717) (lf 5972893717)) (lf 16175079633) (lf 14020088513050138345532) (lf 9297942734051098345516)) (node (node (lf 3288670247) (lf 972881983183716374) (lf 3288670247) (lf 3288670247)) (lf 12765696388194831515674) (lf 3211569) (lf 1080989262411497526)) (node (node (lf 16174686383) (lf 8560181054193896308774) (lf 16174686383) (lf 16174686383)) (lf 66527500738601) (lf 3424633) (lf 9298276037806919712880)))) (node (node (node (node (lf 1204359) (lf 1022431474152505358) (lf 1204359) (lf 1204359)) (node (lf 11437512781245968695318) (lf 114361960628284) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 614443) (lf 117656804573189)) (node (node (lf 1140973581) (lf 124807858864198) (lf 1140973581) (lf 1140973581)) (lf 5973286983) (lf 1728691) (lf 1035945571099918422)) (node (node (lf 10738679948) (lf 1044917583901540372) (lf 10738679948) (lf 10738679948)) (lf 1769682) (lf 2072825) (lf 8486511174787770613804)) (node (node (lf 3154485291) (lf 999900282681229338) (lf 3154485291) (lf 3154485291)) (lf 53332555735073) (lf 3227973) (lf 9371981919621785370682))) (node (node (node (lf 188423) (lf 127558583386132) (lf 188423) (lf 188423)) (node (lf 11585104750433446215706) (lf 122059078991942) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 8389501029) (lf 1116987274648551468)) (node (node (lf 11879587985) (lf 127558584352872) (lf 11879587985) (lf 11879587985)) (lf 6107553867) (lf 16712130791) (lf 1026943869269082208)) (node (node (lf 1319057) (lf 127556100358164) (lf 1319057) (lf 1319057)) (lf 119311441649815) (lf 3293449) (lf 8264979110216524578862)) (node (node (lf 33538393350157) (lf 8560081971703559094304) (lf 33538393350157) (lf 33538393350157)) (lf 1876195) (lf 3391835) (lf 9372026971011221946454))) (node (node (node (lf 1384593) (lf 124804905271322) (lf 1384593) (lf 1384593)) (lf 1564857) (lf 8523735119) (lf 117656804573238)) (node (node (lf 5838675991) (lf 999883789201260558) (lf 5838675991) (lf 5838675991)) (lf 12322920481182758551566) (lf 1040507) (lf 1144040758250029158)) (node (node (lf 1368103) (lf 7674593214670058078230) (lf 1368103) (lf 1368103)) (lf 16711950553) (lf 3490079) (lf 8486529190285791756334)) (node (node (lf 8781505959783715651750) (lf 8560226086891635212320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076870068535266394310) (lf 3391851) (lf 9298240000213807661152))) (node (node (node (lf 1206973497100812292) (lf 124807321796646) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1459205866317692932) (lf 16174948529) (lf 1080966174210916410)) (node (node (lf 10805780631) (lf 936853185627815950) (lf 10805780631) (lf 10805780631)) (lf 1728595) (lf 1720444884832141422) (lf 8486340038001930223660)) (node (node (lf 3825541157) (lf 7674737329858134196246) (lf 3825541157) (lf 3825541157)) (lf 1126021967331803290) (lf 3473719) (lf 1144046255204073526)) (node (node (lf 8855234388183685070992) (lf 104465416290352) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 136905372803303) (lf 3187075) (lf 124803965157388)))) (node (node (node (node (lf 1335443) (lf 1044959917650018318) (lf 1335443) (lf 1335443)) (node (lf 66524279136297) (lf 14898921532) (lf 66524279136297) (lf 66524279136297)) (lf 1941707) (lf 94567060324396)) (node (node (lf 2214731789) (lf 15235530942) (lf 2214731789) (lf 2214731789)) (lf 7047094345) (lf 8389566565) (lf 1144031962157006934)) (node (node (lf 2214813711) (lf 1044923081459761172) (lf 2214813711) (lf 2214813711)) (lf 1761367) (lf 2040033) (lf 8486529189186280128556)) (node (node (lf 3959775243) (lf 122058542628890) (lf 3959775243) (lf 3959775243)) (lf 1585320401323032608) (lf 3457359) (lf 1135026961187029070))) (node (node (node (lf 1237127) (lf 1022418280549646358) (lf 1237127) (lf 1237127)) (node (lf 1126004372998078634) (lf 1044949469739319376) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1974509) (lf 1144008872412823596)) (node (node (lf 1543675923) (lf 6493929530858903093260) (lf 1543675923) (lf 1543675923)) (lf 14698504387) (lf 16577781975) (lf 1117015861816655968)) (node (node (lf 3422871587) (lf 855768601662275606) (lf 3422871587) (lf 3422871587)) (lf 8191327264458147414166) (lf 3244301) (lf 9297996778346138517550)) (node (node (lf 8707655931444491223180) (lf 936836688792485920) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1876069) (lf 3539291) (lf 8855464095949909688410))) (node (node (node (lf 1646761) (lf 1022413883174158368) (lf 1646761) (lf 1646761)) (lf 12416589985) (lf 16175194287) (lf 131950455947318)) (node (node (lf 117657945956486) (lf 7969714093854136991758) (lf 117657945956486) (lf 117657945956486)) (lf 53331750412361) (lf 2089211) (lf 1135039055815114759)) (node (node (lf 88859811120682653817520134) (lf 792716003963699222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9150593986187843141784) (lf 3326241) (lf 9372026949020989390894)) (node (node (lf 1450033) (lf 1044923081460252704) (lf 1450033) (lf 1450033)) (lf 9076870067985174806694) (lf 3441009) (lf 9298194966416557129828))) (node (node (node (lf 1155211) (lf 1022418282294476848) (lf 1155211) (lf 1155211)) (lf 15369543875) (lf 958547) (lf 117656804573262)) (node (node (lf 14564139161) (lf 999907978457432078) (lf 14564139161) (lf 14564139161)) (lf 6107586627) (lf 17114783967) (lf 1026915279751987244)) (node (node (lf 7046897705) (lf 8560226081394077073430) (lf 7046897705) (lf 7046897705)) (lf 191321466445914) (lf 3227961) (lf 8486466146488078221370)) (node (node (lf 1532083) (lf 972874282710007856) (lf 1532083) (lf 1532083)) (lf 8855486620552901755048) (lf 3416479) (lf 1022407284762116108))))) (node (node (node (node (node (lf 155655) (lf 1022425976460066828) (lf 155655) (lf 155655)) (node (lf 12416606373) (lf 122058542874680) (lf 12416606373) (lf 12416606373)) (lf 893027) (lf 3359103)) (node (node (lf 5301985295) (lf 1044959919931719728) (lf 5301985295) (lf 5301985295)) (lf 98531217821735768226848774) (lf 679987) (lf 131950455947342)) (node (node (lf 12550627467) (lf 1044957168870948878) (lf 12550627467) (lf 12550627467)) (lf 1728659) (lf 17114833137) (lf 8855401020266358947884)) (node (node (lf 11879653541) (lf 855771900465643546) (lf 11879653541) (lf 11879653541)) (lf 1144037465621479638) (lf 3440955) (lf 8855446063959214129210))) (node (node (node (lf 303109) (lf 124805710135316) (lf 303109) (lf 303109)) (node (lf 1515689) (lf 1044953873557291096) (lf 1515689) (lf 1515689)) (lf 1859787) (lf 1008900883591462956)) (node (node (lf 5436219409) (lf 124809469542470) (lf 5436219409) (lf 5436219409)) (lf 14027399365) (lf 8121147447) (lf 1080983764853276677)) (node (node (lf 157231907782670) (lf 96763197653012) (lf 157231907782670) (lf 157231907782670)) (lf 12618104419557713690646) (lf 3293443) (lf 9298194935630231552044)) (node (node (lf 12550791339) (lf 7969741125347505913888) (lf 12550791339) (lf 12550791339)) (lf 15101321425) (lf 3424599) (lf 1117024657037197390))) (node (node (node (lf 1187975) (lf 124804636835862) (lf 1187975) (lf 1187975)) (lf 173731159187500) (lf 2072813) (lf 1008901983103090734)) (node (node (lf 12013756563) (lf 936826793187508238) (lf 12013756563) (lf 12013756563)) (lf 114362766885004) (lf 13872496543863466164280) (lf 1080989263955099748)) (node (node (lf 11342749859) (lf 855771900197208086) (lf 11342749859) (lf 11342749859)) (lf 66526963769431) (lf 3293455) (lf 8412697177994545545262)) (node (node (lf 26941189316623) (lf 1044939577892864032) (lf 26941189316623) (lf 26941189316623)) (lf 1062977070778040516) (lf 3440993) (lf 9372026973210245202010))) (node (node (node (lf 9597722763) (lf 1022435873407041568) (lf 9597722763) (lf 9597722763)) (lf 5033730115) (lf 62129454063665) (lf 981886982408585274)) (node (node (lf 3825410071) (lf 7674638246268285353998) (lf 3825410071) (lf 3825410071)) (lf 12396716473473078722576) (lf 14020088513050675347548) (lf 1144050653854679160)) (node (node (lf 1035923583015338118) (lf 104463671459862) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12765696388745191374874) (lf 3260711) (lf 1080983764853276726)) (node (node (lf 11216124826914660876304) (lf 936853187238428710) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 66528037642343) (lf 3252619) (lf 9150666050922397696102)))) (node (node (node (node (lf 1138821) (lf 1022405085873045518) (lf 1138821) (lf 1138821)) (node (lf 1507492) (lf 122058139467832) (lf 1507492) (lf 1507492)) (lf 909387) (lf 3473791)) (node (node (lf 95667176464518) (lf 124806918537272) (lf 95667176464518) (lf 95667176464518)) (lf 8486466154191170060422) (lf 2056371) (lf 981902375571374166)) (node (node (lf 10805797005) (lf 104463671148564) (lf 10805797005) (lf 10805797005)) (lf 14698569923) (lf 2089201) (lf 8855419034664868462636)) (node (node (lf 15637815465) (lf 855780696558796826) (lf 15637815465) (lf 15637815465)) (lf 1843297) (lf 3309885) (lf 8855473085556978401338))) (node (node (node (lf 1613957) (lf 124807857881108) (lf 1613957) (lf 1613957)) (node (lf 1531963) (lf 936857580318883910) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 1035922481355735084)) (node (node (lf 14026940559) (lf 1044959922079203408) (lf 14026940559) (lf 14026940559)) (lf 15638077641) (lf 7986798679) (lf 1135026961791287386)) (node (node (lf 1297089471455625232) (lf 1044936275599491092) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 135804653084887) (lf 3211529) (lf 837765193437495342)) (node (node (lf 1417261) (lf 7674638256163890004000) (lf 1417261) (lf 1417261)) (lf 1013431976446263456) (lf 3211609) (lf 9150593984532266614870))) (node (node (node (lf 1187973) (lf 1022413882771505178) (lf 1187973) (lf 1187973)) (lf 140200551866543) (lf 8523735143) (lf 1116988374160179246)) (node (node (lf 151734014066692) (lf 999881590177972238) (lf 151734014066692) (lf 151734014066692)) (lf 129756332327052) (lf 16711884985) (lf 1080990363466727526)) (node (node (lf 15369314469) (lf 999887088273063958) (lf 15369314469) (lf 15369314469)) (lf 14564384969) (lf 3293461) (lf 8855446057362144362542)) (node (node (lf 105015240155279) (lf 8560181050895361425440) (lf 105015240155279) (lf 105015240155279)) (lf 108203214782563847118798918) (lf 3359079) (lf 8855473106447699329120))) (node (node (node (lf 13624369291) (lf 1022413883442593828) (lf 13624369291) (lf 13624369291)) (lf 14161600707) (lf 16175194321) (lf 1035930177802911802)) (node (node (lf 3825475609) (lf 855785093800067086) (lf 3825475609) (lf 3825475609)) (lf 15101206673) (lf 16980590828) (lf 1026915279751790636)) (node (node (lf 3825541159) (lf 104463671722006) (lf 3825541159) (lf 3825541159)) (lf 122610245001371) (lf 3244337) (lf 1080990361923141686)) (node (node (lf 11879686313) (lf 7969930279830390702118) (lf 11879686313) (lf 11879686313)) (lf 66528037642313) (lf 3449251) (lf 9372063014101892137072)))) (node (node (node (node (lf 1335431) (lf 124804099964942) (lf 1335431) (lf 1335431)) (node (lf 11437512781245968597014) (lf 14899724348) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 109412288176133264657432618) (lf 119855827861509)) (node (node (lf 2214731791) (lf 124808529952848) (lf 2214731791) (lf 2214731791)) (lf 7047028807) (lf 1126035161941164210) (lf 1080981567373705302)) (node (node (lf 1261708) (lf 792721498568917012) (lf 1261708) (lf 1261708)) (lf 14497235140) (lf 2072817) (lf 8855446056262632734764)) (node (node (lf 3959791659) (lf 8560117997202043240474) (lf 3959791659) (lf 3959791659)) (lf 53332287299617) (lf 3342661) (lf 9150666026733141884986))) (node (node (node (lf 319495) (lf 1022405086409916438) (lf 319495) (lf 319495)) (node (lf 94905178115550791936065562) (lf 999917878491414608) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7315693613) (lf 1135001672419213317)) (node (node (lf 14027071633) (lf 6493893502061884063756) (lf 14027071633) (lf 14027071633)) (lf 1663171) (lf 16712130775) (lf 1026943869403299936)) (node (node (lf 15100813457) (lf 1044949469739221012) (lf 15100813457) (lf 15100813457)) (lf 122609976631495) (lf 3326217) (lf 8412553062806469427246)) (node (node (lf 97318390243469) (lf 7674674284960909033504) (lf 97318390243469) (lf 97318390243469)) (lf 1892579) (lf 3440987) (lf 8855446081551400173658))) (node (node (node (lf 1646737) (lf 1044959918455324698) (lf 1646737) (lf 1646737)) (lf 12819243169) (lf 8523735087) (lf 123154362794038)) (node (node (lf 5838921751) (lf 6493974567954688507918) (lf 5838921751) (lf 5838921751)) (lf 12322920481182758518798) (lf 1007707) (lf 1117024657909678192)) (node (node (lf 56628540203047) (lf 999890386807996438) (lf 56628540203047) (lf 56628540203047)) (lf 15101272217) (lf 3522847) (lf 9298185929530488422446)) (node (node (lf 8781442908838841073806) (lf 999917875270189088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076870068535266394278) (lf 3457387) (lf 9372026976508780085344))) (node (node (node (lf 1206988890263601156) (lf 1022425978204897318) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 13490495683) (lf 8892402629997261095088) (lf 1116994971229945914)) (node (node (lf 12416393367) (lf 104463134851086) (lf 12416393367) (lf 12416393367)) (lf 6107619411) (lf 210015244730486) (lf 8855274919476792344620)) (node (node (lf 7046766629) (lf 999907978994302998) (lf 7046766629) (lf 7046766629)) (lf 1126020317460381850) (lf 3506487) (lf 1026922976333381690)) (node (node (lf 1466419) (lf 104465416552496) (lf 1466419) (lf 1466419)) (lf 136905372803301) (lf 3219847) (lf 1022399588180606988)))) (node (node (node (node (lf 1597587) (lf 124804636262420) (lf 1597587) (lf 1597587)) (node (lf 66524279136281) (lf 936857586895552582) (lf 66524279136281) (lf 66524279136281)) (lf 1941675) (lf 963864884028997637)) (node (node (lf 3288473613) (lf 16846143678) (lf 3288473613) (lf 3288473613)) (lf 7047159881) (lf 2023543) (lf 1008926172358901850)) (node (node (lf 2214780943) (lf 104464745021460) (lf 2214780943) (lf 2214780943)) (lf 48934106488855) (lf 1974497) (lf 8855464070661142249516)) (node (node (lf 11745468587) (lf 122056126201882) (lf 11745468587) (lf 11745468587)) (lf 1585320401054597152) (lf 3244369) (lf 1080987063388209230))) (node (node (node (lf 1368199) (lf 124807321665558) (lf 1368199) (lf 1368199)) (node (lf 1126004372998078618) (lf 122060286951512) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16175177901) (lf 95666571952174)) (node (node (lf 1812111379) (lf 855768600991186956) (lf 1812111379) (lf 1812111379)) (lf 14698504331) (lf 1144050661371723990) (lf 1117015861950873696)) (node (node (lf 11208532131) (lf 7305604289999667413014) (lf 11208532131) (lf 11208532131)) (lf 9076770979996205891734) (lf 3260685) (lf 9371783754641110941742)) (node (node (lf 1062946280693907596) (lf 891817190561988640) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 107598678076773038304280644) (lf 3244381) (lf 9298185953719744233562))) (node (node (node (lf 7379454317793767374980) (lf 1022418281220735008) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1515697) (lf 17114718439) (lf 136348502523958)) (node (node (lf 117657878806662) (lf 999887087736193038) (lf 117657878806662) (lf 117657878806662)) (lf 62128917192783) (lf 2056411) (lf 1135039056553410672)) (node (node (lf 783718705347707014) (lf 999895884366217238) (lf 783718705347707014) (lf 783718705347707014)) (lf 1794139) (lf 3178789) (lf 1080966172666970166)) (node (node (lf 62125695688749) (lf 1044957170078908448) (lf 62125695688749) (lf 62125695688749)) (lf 1908841) (lf 3457393) (lf 9150666049822886068324))) (node (node (node (lf 11611021453) (lf 124807321878576) (lf 11611021453) (lf 11611021453)) (lf 1646789) (lf 958515) (lf 119855827861582)) (node (node (lf 1269787) (lf 7969930266636251168782) (lf 1269787) (lf 1269787)) (lf 6107586579) (lf 17114718431) (lf 1035922479140945964)) (node (node (lf 11342766245) (lf 972859989058846742) (lf 11342766245) (lf 11342766245)) (lf 123710025195735) (lf 3277113) (lf 8855401027962940342330)) (node (node (lf 1466531) (lf 122057602596912) (lf 1466531) (lf 1466531)) (lf 9150634525732254580904) (lf 3441021) (lf 1022408384273760268))))) (node (node (node (node (node (lf 155659) (lf 124809469067276) (lf 155659) (lf 155659)) (node (lf 12349489316) (lf 1044939579503476792) (lf 12349489316) (lf 12349489316)) (lf 893003) (lf 3383707)) (node (node (lf 81605370723237347941498886) (lf 124807321944120) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 127008023044291) (lf 111830139851395718072385586) (lf 136348502523982)) (node (node (lf 14698111115) (lf 720658405899026452) (lf 14698111115) (lf 14698111115)) (lf 14698602707) (lf 2089213) (lf 9298122878036193493036)) (node (node (lf 12416524453) (lf 7305631313796454940698) (lf 12416524453) (lf 12416524453)) (lf 139653010940122) (lf 3473723) (lf 9150593969139103825978))) (node (node (node (lf 565253) (lf 124806381305876) (lf 565253) (lf 565253)) (node (lf 1515673) (lf 14899724380) (lf 1515673) (lf 1515673)) (lf 1859755) (lf 1026915279751708677)) (node (node (lf 9731956877) (lf 1044959921408114758) (lf 9731956877) (lf 9731956877)) (lf 14564270277) (lf 8523800679) (lf 1080983764853276679)) (node (node (lf 1318945) (lf 1044931877552914452) (lf 1318945) (lf 1318945)) (lf 12618104419007622332438) (lf 3416479) (lf 9150666019036560490540)) (node (node (lf 12550758563) (lf 999890387479085088) (lf 12550758563) (lf 12550758563)) (lf 15101272273) (lf 3473751) (lf 1135039055815114830))) (node (node (node (lf 1253511) (lf 124809469149206) (lf 1253511) (lf 1253511)) (lf 12819325103) (lf 1941677) (lf 1026916381612605486)) (node (node (lf 14161240211) (lf 6493929531958414721038) (lf 14161240211) (lf 14161240211)) (lf 1062963874826322060) (lf 13872496543863466033208) (lf 1117018060974129252)) (node (node (lf 11611185315) (lf 7305631311597431685142) (lf 11611185315) (lf 11611185315)) (lf 66526426882121) (lf 3195157) (lf 8855419035764380090414)) (node (node (lf 11142328842871013457934) (lf 7674737335355692335136) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 1062977070778040484) (lf 3490145) (lf 8486529217773582450784))) (node (node (node (lf 10403029131) (lf 124809469231136) (lf 10403029131) (lf 10403029131)) (lf 5570601027) (lf 13577312605488510992464) (lf 1008908580172857402)) (node (node (lf 2214797333) (lf 792711605917188110) (lf 2214797333) (lf 2214797333)) (lf 15101206729) (lf 14020088513050675347516) (lf 1144052852877934716)) (node (node (lf 1384489) (lf 122055857504278) (lf 1384489) (lf 1384489)) (lf 12765696388745191309338) (lf 3309863) (lf 1080987063388209206)) (node (node (lf 11879702701) (lf 104464745463846) (lf 11879702701) (lf 11879702701)) (lf 66528037642341) (lf 3375481) (lf 9298240003512342544486)))) (node (node (node (node (lf 1204357) (lf 1022407284896333838) (lf 1204357) (lf 1204357)) (node (lf 31339772698647) (lf 1044936275599786040) (lf 31339772698647) (lf 31339772698647)) (lf 909355) (lf 3506559)) (node (node (lf 95667109314694) (lf 1044959920468590648) (lf 95667109314694) (lf 95667109314694)) (lf 1646665) (lf 1859795) (lf 1008923973335646294)) (node (node (lf 10738679948) (lf 936831191234035732) (lf 10738679948) (lf 10738679948)) (lf 14698569875) (lf 2089185) (lf 9298140892434703007788)) (node (node (lf 15637881001) (lf 999895884634652698) (lf 15637881001) (lf 15637881001)) (lf 53332555800657) (lf 3350935) (lf 9150620990736868098106))) (node (node (node (lf 1105927) (lf 124808529051668) (lf 1105927) (lf 1105927)) (node (lf 11585104750433446281258) (lf 999913479773749318) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 7584194661) (lf 1080958476085460997)) (node (node (lf 11879456909) (lf 15235530844) (lf 11879456909) (lf 11879456909)) (lf 15638143177) (lf 7986798647) (lf 1135026961925505114)) (node (node (lf 1319065) (lf 114361960628244) (lf 1319065) (lf 1319065)) (lf 122610110881943) (lf 3227913) (lf 7896044228741662457902)) (node (node (lf 33538393350181) (lf 7969786161343779700768) (lf 33538393350181) (lf 33538393350181)) (lf 827491) (lf 3277145) (lf 9150666042126304673878))) (node (node (node (lf 1646725) (lf 1022425977399590938) (lf 1646725) (lf 1646725)) (lf 139650796044462) (lf 7449927759) (lf 1135002772669693998)) (node (node (lf 151734215417860) (lf 855768601125404686) (lf 151734215417860) (lf 151734215417860)) (lf 44535523106831) (lf 136904835801273) (lf 1117019160485757030)) (node (node (lf 15369347237) (lf 8560009908611962896406) (lf 15369347237) (lf 15369347237)) (lf 16711885015) (lf 3408159) (lf 9150593962542034059310)) (node (node (lf 105015105872015) (lf 7969930276531855818784) (lf 105015105872015) (lf 105015105872015)) (lf 108203214782563847118798886) (lf 3424615) (lf 9150621011627589025888))) (node (node (node (lf 7453250302387237781643) (lf 1044959919126413348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8338874188302428700867) (lf 16175145169) (lf 1035930175722176519)) (node (node (lf 5972959257) (lf 999900281875922958) (lf 5972959257) (lf 5972959257)) (lf 16174948497) (lf 2089087) (lf 1080958476085542956)) (node (node (lf 7046766631) (lf 122058542596118) (lf 7046766631) (lf 7046766631)) (lf 1126021967331868874) (lf 3309873) (lf 1117024657037197366)) (node (node (lf 11879686289) (lf 8560226090190170095654) (lf 11879686289) (lf 11879686289)) (lf 66528037642281) (lf 3473785) (lf 9372081028500401651824)))) (node (node (node (node (lf 1335435) (lf 122055320952846) (lf 1335435) (lf 1335435)) (node (lf 11437512780695877238806) (lf 122059078811708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1958125) (lf 131950455947269)) (node (node (lf 3288473615) (lf 138002669486160) (lf 3288473615) (lf 3288473615)) (lf 5973286981) (lf 8389599349) (lf 1117010364392734806)) (node (node (lf 1310860) (lf 828750296124751892) (lf 1310860) (lf 1310860)) (lf 1720516) (lf 2072801) (lf 9150593961442522431532)) (node (node (lf 3959808043) (lf 936853186433122330) (lf 3959808043) (lf 3959808043)) (lf 1585320401323098192) (lf 3227975) (lf 9298239979323086733370))) (node (node (node (lf 581639) (lf 1022408384944848918) (lf 581639) (lf 581639)) (node (lf 11585104749883086422042) (lf 8560262142076933308496) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8389500973) (lf 1135001672419213319)) (node (node (lf 14027202705) (lf 792710503452540940) (lf 14027202705) (lf 14027202705)) (lf 1794251) (lf 17114783975) (lf 1035951068658057312)) (node (node (lf 1843361) (lf 14898921492) (lf 1843361) (lf 1843361)) (lf 135804653068487) (lf 3178765) (lf 8855274920576303972398)) (node (node (lf 792728653582860428) (lf 999900283083882528) (lf 792728653582860428) (lf 792728653582860428)) (lf 1859779) (lf 3473755) (lf 9150593986731289870426))) (node (node (node (lf 1384601) (lf 1022407286104293408) (lf 1384601) (lf 1384601)) (lf 1564849) (lf 7449731119) (lf 126452897726518)) (node (node (lf 83573018345606) (lf 855771899660337166) (lf 83573018345606) (lf 83573018345606)) (lf 12322920480632667160590) (lf 1007675) (lf 1117024658043895920)) (node (node (lf 88858040197222780681601030) (lf 6789194535126662774806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16711885001) (lf 3211553) (lf 9150666020136072118318)) (node (node (lf 8781505959783715651726) (lf 8560262115688654241824) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8781695141208057757862) (lf 3285391) (lf 9298276029010826690656))) (node (node (node (lf 1206988890464952324) (lf 1022431475763118118) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 1614019) (lf 974965) (lf 1135009369739460666)) (node (node (lf 14563877015) (lf 122058542530574) (lf 14563877015) (lf 14563877015)) (lf 5839151171) (lf 210015244730478) (lf 981879282807193644)) (node (node (lf 3825606697) (lf 8560181045397803286550) (lf 3825606697) (lf 3825606697)) (lf 9224371956382669815962) (lf 3522871) (lf 1035930175722340410)) (node (node (lf 3959873587) (lf 7969930285327948841008) (lf 3959873587) (lf 3959873587)) (lf 9150666052579048063176) (lf 3375485) (lf 1022401787203895308)))) (node (node (node (node (lf 7158066364012550996100) (lf 124804904730644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1405154423445192728) (lf 122059079794758) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1958115) (lf 1008900880973791237)) (node (node (lf 5435957261) (lf 1022431477910601798) (lf 5435957261) (lf 5435957261)) (lf 13490512069) (lf 8523817079) (lf 1026940570734198874)) (node (node (lf 1812127759) (lf 1044926379994693652) (lf 1812127759) (lf 1812127759)) (lf 47834326425623) (lf 1144052860462170336) (lf 9150611975841031946284)) (node (node (lf 11611234467) (lf 6493992592248802672672) (lf 11611234467) (lf 11611234467)) (lf 123710025179345) (lf 3293521) (lf 1117015860944044110))) (node (node (node (lf 1630343) (lf 1022425977131155478) (lf 1630343) (lf 1630343)) (node (lf 1126004372998013082) (lf 1044953867785830488) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16980484325) (lf 963865986829303854)) (node (node (lf 10403111059) (lf 7674638245168773726220) (lf 10403111059) (lf 10403111059)) (lf 13624713357) (lf 2039929) (lf 1135030260460388448)) (node (node (lf 12013854883) (lf 999883789738131478) (lf 12013854883) (lf 12013854883)) (lf 9076798002144061472918) (lf 3162383) (lf 1008901980485697582)) (node (node (lf 1062944631225090188) (lf 936853186835775520) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 107598678076773038304280612) (lf 3318163) (lf 8855473103149164445786))) (node (node (node (lf 1006739467) (lf 124807321747488) (lf 1006739467) (lf 1006739467)) (lf 1515681) (lf 16040911023) (lf 138547525812278)) (node (node (lf 1253401) (lf 855775198195269646) (lf 1253401) (lf 1253401)) (lf 53331750412305) (lf 2056379) (lf 1144046255204073477)) (node (node (lf 8486285992611741450374) (lf 855785094336938006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 51133398278171) (lf 3195173) (lf 131948912164918)) (node (node (lf 62125695672337) (lf 6789194543922755797030) (lf 62125695672337) (lf 62125695672337)) (lf 62129454243941) (lf 3482023) (lf 9298240002412830916708))) (node (node (node (lf 1187981) (lf 1022425978875985968) (lf 1187981) (lf 1187981)) (lf 1876165) (lf 974931) (lf 123154362794062)) (node (node (lf 6107389979) (lf 999913476015652878) (lf 6107389979) (lf 6107389979)) (lf 1761491) (lf 17114587327) (lf 1080958476085739564)) (node (node (lf 11879653543) (lf 999917874599100438) (lf 11879653543) (lf 11879653543)) (lf 140202699612375) (lf 3309881) (lf 8486484160886587736122)) (node (node (lf 1466515) (lf 104465953161272) (lf 1466515) (lf 1466515)) (lf 9150666052579047833768) (lf 3473789) (lf 1022413881831981068))))))
set_option maxRecDepth 524288 in
private def p17130 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x121e2f18486808714d4021452d8a66010a292c52d0085002e292800a8a47148c00545b382820f02119c0ff0462121426982330826120420784f10c1217ec2d9836a89ef134c27b422f89ae08ba11bc4d7046d08c626b8230846b135c11a44e589a21392275c4d109d50d9e26a836686d713541b5436389aa0d8a1b2c4d506c90da626a8368877f0ebc1df43c1875e0f02546c03b15190fd61da83f48b63111c2d84a8582fa2a12145c03f05152aee01d8aba95ab114c54e4a7d82fa29f20aec03d02b9057e01e815e82c300f40b04165807a0592146c03f05190a2601f82888a03136c2804163807a058a0a8c02b02a10dce26e837286e313741b8437789ba0dda1b7c4dd06dd0dd626e83748873137456a426f876e09ba047c039011d0f6e1da83da81b300ec06c40dd8076037206dc03b01b5023601c808c811300e4044408b8072022a06bc03b01ad0f1e1d983c687b30ed41ec43d7876a0f5a1eac3b507a90f4e1da83d2847b137c11e43c987660f221e2c43907892ace01e8ab28a431484005430b814202944da4309884e06a40d3849506120c2c00f406f884e10940378a9e95e300e401e81d4950f115404284f9150e0722566c03f0675287e1a7833a937b23dc51082cf143d235e4de88d7059e26fa1e7c3b108a212bc1e745f9959a17e21e7c155079d13ce26884f295df126c21984e789a2139a544c219041913a626884e889e7139c54484f28b37177c2cd4aed88520b2a575c4d7032e08ba574c1f1038117862f682f30bc105a60b4887894ff010c53f807687eb11641ea43c587660fd41e245cb8bbe172a297c5e50a5e010a570cae100852b9e1bc8aae8a6314c40214ae58b5a151e2fa854694ff2a0c296457b8ab204b22b6c57b0ad914e653f85388ae317b42b84ae38bda17862f084868a7f17cc29f4a95895a0c8454a83cc950717d429c40b381f202cc02e46a1816a017203ec07d03791a7e350869f00b91ace35986b500b914c629880cb0bae152a2d7c043150616ba570c52f0bca167256fc0ad00b92b7607d805c95b70654121823283af116c0eb458b8466162c1b54ac995920dd4215830f061a068c0cf801e95b313540fb80ff14d20d942c5c58b0b2216ea56bc4d715792b1e2588ac68b4b17b42d24ad586020dba548c5910b15074e0f381d28c0b079c0eb45d18bbe17422c0c4d7152113ce302858109a613cc240822e95a729dc2fb4ad185ea0d8a567c4d701fe0d9a566c5fb0b852b2e084823e952f0ec454b444d894e11342784ac9884a123c1ba4ac781aa085a554c28307992a862e38aa0948b08041888a4384ee007a120c4df14860904522820104062aa2562ca830085290e26f8429034e06a45214ac38ab215ee2f2857a8aff16fc2bf45d585ea0c8a20ac5d508292a9e26f84930402080c55383768a4f149c2fc423f89be0694123823e956b09fc161452b89aa171c2958aa0849b2ad42d2423b89be069412684610476122c2804a57888e295a560c343062516c60d08a568a5716c4278852b08ee17dc2724abf8c0e16c2550c4d506ce0d942068aa089ef114c27b4abd895613d22e3c4d10c0a182429585270bee16cc55e45298a52171a55ec36706ca101c23d84e4957702fc06e4ab989be08fa19fc303060a007a19dc33f09120cea55bc45509f12ad62f6860a87a30ec41e84ab3876a0ee40af45b98a5216e2558c4df04812abe2698aad09ca17dc29585b10c0a29aa556c2b308a6134c23b847b09e229cc1b14aab8bf616ca554c2bd154f0aec00f42b585720ad400f4a7394e616ca552c4491547134c27b4a93888e2a4a2e7c5cf0c152a8623f84f0953f0edc1dc801e953b12a427845d99492176254dc44909e12a6654486048b9f17b42e74a9785060f4254ac5d10bbe169a549c081037d2a460fb822e951f065c0fb8236951b03dc06b44f189a613c2545c5b11513181c2fb45698bbe15a2543c5690bbe1832542c03d02ba117c53d4a838bae14c2145c26905152a062a38a7f8bea155a194c329065a125214ec29d13ae0a6c4e7429d853a0a644e94a7d827a0542276c24309d9267e430829110c5157e0b5817913510db60bc8175133d0cde01e818100b907861b6842a835f06742238171856e10aa000c171001200040d781430abe078219ac337066a12524d5c3b509b612dc24a456b84a609744d5455f8ad617d42af4a7b82fa00f409e816085cf0b9c02e4583846e04942c185fb0a9d29e6042812289f3134c25584f894ef181c2c04a7589a607dc255823714ba13ca539c5270c110fe61fc837694e307ec1054a6f87660f12536c30114b3137452c4a6b89a6114c15984f108fe0d8a534c0ff046d299e52485c094cb07ec104412181aa0482531c14f041929860a78a5f876609fc1e44a5589be07ec11d44ed89a613b429585f714aa160c293860909ea13dc23b840309cd2956118847d14a929763048a5b8bf6160a276c4d30b021814118848109e910fe21f84d989b213b252cc2b706e9295e04081bc94ab08cc20484e694a7137c11d4a5189a616c42d9852b0a4e17dc30484e5080613c2526c0ff032e29341b24a4f8fce111626c8444949b121411b4445888a13b22e9c19309e6105430485fb0ba5292e26a80ff046529263038604948f08a41044a4586ea124c1204a4386ea0fe6186830f003d0fde1fb805b07f1) (q (ReplayFast.packedGroup 6 0x2eb613f860706320c5c1578bab85fe0d6a5d4c3e707792e9e0ff8208974b165423445d98bb213c22d9c2710b652e8e0848a6c97430c1c52c4b3788862cda184c4df06110b362ec84668187030c0608494858b0b3420d82c4973f08040d38ab0973b087c5cdc57f0a992e661e58158972f107421482c8972b11742804b9387fe015c1ad4b9180a20d6a5c7c48906252e3607c835a9717133c1ff4b89852a14ba5c3c18f055e133c2004b85818a12525c1c0bb01952e061e1840096ff14ec2a480ce96fb02f40654b7b88de0bc25bcc05f010d2dde03280a701152dd62788b7394ba08ba5b8c20904162dbe0c3815096db0de45064b6b8b1e13125b4c097012a26b25b3c0a3013223524d8c9b113f60e544fc45eb853e17aa5b2c58f0c1506d60da8150858f00b401482c6950f05545434b6381e6036a5b0c53d0a95036605f80d896bf064c0e34b5d954613d4201847709c9292e0cb8a4a96b708641044b59855e10025abc413046d2d5652d85cc89032a8c27a840f090208da5a9c45515452d46122856700152d3e0cb85cc969b026c03b4b4b81fe08d25a4c433086e1c72184c1fb061229525a3c155158d2a662728a9909e92d161848ab0968707ec5234b3188c22cc25a0c43709c912be25784a50fc92cfe25983da913b091c44e4b3d88a613e259dca5115412ce60fd8ab0966f053c1e345cf8b9e0f3a591c1fb047928362e384f48bdb115c2f649fd83ee03fc11b8413159d22760d28a54913706541218580838f021422b81c691330204223819d03ce06f23b9c0dd1576030411e448783ee2b1a191c48706451d8e10784c68bab035425885d48ebb0acc042845705a51bbe07b80da8cb30d9c15987a483cb11140f244bd85fe0c4a101ca8b06cd0796101843903ca143c3b987650ee2146c3b7849f09ea182c09b84970406134432d865916221d743b1889d113622644e182f515c607d44fe8495097a134424b849f05ea13d4305889915c607d4377865b0cb208f452981050202108c0d38b23003e0d0c13b831093fb0c1406e896f023a046447b899b00d20cfc0858937834e294a3aec25314ca1bbe3ae80ff09da1bbc2b6c081022d079610184390ece1dc4101876506f2079428f84bf144e094c12b8259141a27f44ec8177025208842bc8547019e24da0f2c7650ece1dc41bc8203144e0de4129825704b2092450689fd13b2286c3ae80a102ee04a4121821f0ada0792599c3a716662cd64bf811d12012cce1d583a713a92cc612585008ed7151c292420384061dac1d08b2f86020c4a596c2b716492cae0848a58961f0d0c584c219098d1dae3b58af5888a1dc2570c31701f20a9c1ad476b8406196c32c84e10ed6147c5368301020e040c11485a104112ae61a783888edb07ec24a476b89ba196c32c84fb060229b40838103153e168424a42e395c20b8a101c2030a1e2c441c5420384060e1a3afc43309361392101c2030a0e1dc2101c50b0eca1d9c3af838309fe0de43b7849705660bfc27e84fb09b6196c32c876d13561dac27285f7157e0d9c56780fd0eba08fc55c8b0f0352080a3b5c43314861daa3b6c3790ede125c15984d50eda0ec42278b0909ca17fc2fb8415157e064457a4b09885a10cc3b5860704fe2c241ff818907912ca60d381a9067d2c9e264831888730adc21c4ae9848e2ba2592c44701020b22591c60b0b1e169424b83210986131c14083dd04320f4c2458208964329441b18407081a139454c84f0849b09341914b1f8b8617042938a4909ca100c278439f856e110413f8adb073e0b0a58ec34309852c6e180831096332a6427342418212090258bc26905112c561808a4384fe0c5a2d0c1fd14860c5a243c5a1090d2c4e22e84b705420abc1e94b1185fe0d2c1894b0f876a0cac19483d307b604fc586c18302b92c2e30084e48b1b2aac1b14043804e163402145e78bae130c2cbc5970bcd2c2617f834d05520c52583c3dd09852c1610c8206960701a40444b018a4e17a257fc0bf01ea035a57ec18f07f52bee24c83e109892be60d08ab095ef01a40474af5959e0d9c3ae80fd15712bce296853503c52ba60d28a5295b70c0413f831095a30c1c55e4ab588822ad2564c06901152af615b836e8c0f11043034aa99516139254ac0ad011929fe08d839a94d314a41cb418d831a0fea0f7c2b306c507b60f781ed00b9291605f80d68c0f09fc53745fb8a5a14d40f245f5868a130a2f9c197046d16662cc85a5064117b60c984148bd709a414645e587c2130a101c2031489178e0108a7e8bbf1374564458b89ae162a2c1c4d70b0517761d88a9487f313741fc45d7895a2aa22e6c4d714d1172621e8ae88b7f135c56d45a989aa2b422b5c4d315790f3612f856a877b0ebc1de427387620f320a1c0250285009e013827280eb008403a4071804201c2039c02100e501de0108076810f00c40434159806a05620adc03502b5055e01a8156819f008c06740cd80460332065c02301950a1601b828489eb134c27a45978c0e17322b2c5d70ac915862eb85608a7b175c29e45938bca164a2b1c5e50ac515262f285488b2317942cb45778b2215da2aac5910aa916862e485a88aa717242a944158bbe10522cac5df0bb9163e2f685ea8b1b163c2ca456f8b1e16822b3c5bf0b1914d62df856e8a6716fc2b345238bea148a290c5f30a41) (ReplayFast.packedGroup 6 0x2eca1cfc39f0871312e0ca8445094a14743dc8c4986022ece15b8c1096ab2d543044741894a1d020d1c42303462fb25bac1970bc20ac46084b198486139a133c58f04cd178626b8455032e1052133c3af0932178458c4043977e18342e5860b094a07dc26b83af0932110c5eb82cd17522b8c052821d04360b84133804296332ea452e827106860c4252ec499176507b6153831680fb07b403e46eb832a27dc11b458b83ee08dc54781950dd508ce1198a5d0b15184654886110b1216e417a84f1081a0daa205ca910c22161417a840b15c5139e252849709cd1bfe5df84f108a61bfa3a0cbbf09e2114c3d3458188aa1d02273c1f716ea139c2c08b18988f12ec22f83d48e83114c3a04c4588b20f5a621c0fd17db11545f64c258986119c1a18c2496bf07745af42b980f60ae41644c35810a23da58ccb75163116062fb840f14ee160219ccc3506711be659e86f89883116425d83f107a530fe0fb8236987b0adc5f7404d88760132302c4610c0930ee15282f096df2dbc5384c37847a124c5954c1183ee0dd407e8c3709e9169e60885a6950f064c5434c39832229d2205c40b09e130de52e8236986b2f3c1a04a7394e62a72619cbb508422fc260ec2b3183930c621181bc985f114c27845b3859616cc2e44c2d8222045c033810a98572d24272402b8056082a5dac4b9176914b625d852c98531154278473f88aa114c39f4bcd8102044a163c109164506be15b8bf0809f136c23081ae809b013c0168029009a2f3416349c191ea25b408e89c0984f07a40ce8a5693ef03f40884713872627da380c70117fe1c4a612c2d90759308e14d852e984312cc1e94c1f823e240a60ec4570829306e01e803f07b50ce625c8338983302045cb8a5681a303441a04c1789ae16d42dd8ae31522104411b4c15805600a40db49b7803a042a0b8c43b02e106fe0a381be87f326dc2ef896086ef0fe41bb8ab08fcf1fac3ef83e10fcd1fa61f387e8850f00fc143801e982706040af4c118ba20f422c6ca9d05ea1634304430f8ad215ca186caa704110af615d8bc106e20dcc18782bd003d0aee18682bb06dd303e15b8081088e0b2a57cc1fb15f10b9e17682e6981b0aec5e081109817139c569858097af0f9c5b5cb6b177d110e224842f177e0f9c221458b81fe2a8c27a840f081a11fc2c5412388aa021409184f0968b039c5eb452d89be2d120b9c1730a59056e0b7815a8bcf12b42f34b33874a2cca526c4d714992ec62298bb097270abc5c94baf83ee2eba5fbc45d17ed302607480ce97f30abc5fc46a180761a82603c0e701952e660b78b98980b05cc0a14b8b831e2e2a57dc4a115f52f460c48bd0975310bc5d443b1889e0ec25bcc09316f106d60c281b496d302645b44b67814a2d9a5a4c43116912a3e26b8a8e960b05f45824b95896e2e52542c13d15090a2e14f828a94fb00ac53e4bf7896e0f222efc11d11dd09e60ff8bf6834703f42ef414f829e2a4c13c81a3033e007c601c1ff04152dd6201840916e92b760e4841305ad062e0c58adc9803117c1eb4bff89760f625feca6f02a12fee0568ac88a7314e40964bf988de1324200406d80da01ac2154bf783fa007a059c0b3022d1a8607986a08edb137c3b64b91820a040454f41d980aa2e420e8c1d9084607425f7c37306ea0c1c1c4490192020c7447d412397de048a5faca6707392fce0548ac897e30c1c1bf836e824315ac0908bef8aa6183a0ebc1eb03ad2fb60cb8a74946b240451a82cf14612fae14183e10bb92e162868386818f031c5c24be980be2fa252fc44114bd2fa6049807297cf0a8402e4be5839e2c0a0e0c57f044506de0db841d03812e0e0708b8297c70a8c144406180c201ca5f0c30106e92f7e07d833697bb155c0964bdb806e2e22007c00f00260172006c00d002201725ecc20509292e6e5cd80ce96fb039c5be4bd5865e2f525ebc023025a155c2ac8547000b14bc00280ca8a63008c2984bd581ee03625e9c2ff06812f461548b808a5b15fc10f415b806a0a541e5852d0a66056a572c0eb01962b941a44bcf817e2a325e6c2f108760b2a58bc29f162d21be0348a9e90d71194431416990d605a44374089814e0222435c17502de21aa044c06501112f2e438888502d621e2438c17902de21c25e2c2a117892f260e2881a859b10bc16647c797921f1c1f387cc97930f841f287c88bf702842fd4bc785ea0d925e2c3b5076e0cac1464bc395e22a7a5e0c1070206007a5dfc449161b127c27845af8b5e0d2249bc18102c10806100893687930f6c58683d284f3110413c83c8975312645d44429856e0dca1bbc49306ed0fe621481a703520fe25dec2f506d52eee21983e1077d2ee61da84bb176f0bfc24a4b2189520bd42eb4b19963213c22ebc37916410ec61d885d69517139454581ee9603139458084c285a70b74159844b08620de427285ff0bee18042cd8abf0a520b4c53f8366976b0dfc28045e788960ec41f285e6954f03d406d437786ee0af45534339860e0ce22bdc52f0af52ece1f384c28b2f182c2c784c284e7130c2cb82728bb7163c2ed4bb185062b54306859b05a12ebe0ca822e878b09fc1e24ba587ba181a582c13d02b90b36224849f07ce0b342784a61888e29821dfc60d0c16172c2c783bf098a05045824443974a18320dcc14f088606e25b5cb6b0c15))) (q (ReplayFast.packedGroup 6 0x99c059844500861c3c305858f094a07dc26b804d0e420ebc24c8ae305e60bd438381eb043208341048a7d03fa05440c48c470e4a0f8456084c283d712642c78571094a2bec10884c50e4a054c625404d80160e3425f82cc808702cc22284a500862ecc3048a5b088a02cc13380430b1603f4005838d056e13bc5f7404395ae135c0fb860b05d20ebc252849915c60bcc2b8821b09ba002c1c6804308b607ac15b8a5918220134083810303222f0c0b8404385e6099c059800b088a129415b8c11032a18d4021872885d3137413380b3088a129425f82b7189206440ca87210766110452f8adb0c0e10ac0c482af08b6117c1ff42978892119a133c0b3088a129414b82e90932099c18082b71822065c44c875485d30a5c44c8267094a11140598bb303ee135c18082b7182210240cb819b0ea9099e13382978166111414b849905d21ab4357814f0f790ba656b860914b6226453081f7169e1d5214bc297001622641c684ef045a093c1c38a26852f29842528445001602cc44c8ad70c12296c3058081071a13bc0fb84d7045a0ba42048405046e2b8c1af87bd0e9201e43e181f114ae1e6c14b8b9685d31294222800b0166226456b860d0b961824223808105d21ef43a483af00f217843e182b10b650ba652d81f705d207c452b81910b990ba6005838d088a13bc25f851e833313745978329071102ce059800b071a12fc0cc82cd092e2c6415b84a503ee135c1808b2f14da304418b8343020e040c204802d15ae182c0cd858f0c56131c2d08b5a8333002c1c684bf03320b3613f8bad062e0c6407d82bd892608220ccc0b3163206642048403086629d407f870a833312940058497163202cc0fb84d703321c2c0cd84f108a61bda0cdc3af0c1a182c2e5858f15c60bcc1898317068609c40cd4297810a0e1c1278a9511ed099e13f8c0e8463163c0acc60704fe0f7458e831081672984059411383e2020413f8aed14ad02ce252800b092e02cc2198199022605620cdc3c1098e050454441598102045c08a8127026604bc07e8bed02b22cbc596834305b22fd456b41598102226432087470c8607c42e48c1902960ba402e40b3892e002c2528159094a066c1808b2f062e0d0c01682a7056e30440c8840f032e13c4305858f0165066e44c808109c61d120ccc3791531056607f8b6c8167131c10c820d029622640408a570c8e02ca089c00b097e13bc222838d08c6147a03ccbbf0c16163c166838f14b9002e25f84ef088a01e4231851f001603fc20581f700f22efc3048a5b046e0654208800b0c16129426b8159092e2b8c17a811316221872089c4d703ee2efc3058411094a2b8c17a82fb05fa06540cc819b081215c410d81130a4616b411883dd0c0e2c443814231977e182c2c7860d0b2a1124252846709862dac14c821d069105660fb8bbf0c12296c11b84131556056423d836a82b307dc5df860914b608dc0ca84450332066c2088231094a182c26b8ae305fa0bec31a8158843700d4019821682b318dc5a8400b80f204dc14b856d092e002c4fb8bbf0c12296c30584a503ee135c11b841115c60bcc521400b977e2c6424b860b0ae218342e584a503ee135c58882670e0604443138629158e03f45df860914b6182c2c784a503ee135c5f682370822066c0cc8ae305e60c4c1a182f905ee131c261800b04360f942998158852f01e42058137088a0a5c4fb8bbf0c12296c0fb8237032a0e7c3874297977e18342e5860b08920a5c0ca89f714e90a5e25281f709ae099c3904113977e182c2c7860d0b9612940fb84d7075e12642218bd7059a2ea452e8ae3014a087410d829705ea16ba03cc113163201e415e8715113202043a684e39886045215ec1370ada0af2205c1370ad90af60898079026e2c6424b84a503ee135c5888705022203f420582bd0e19102e09b811101fa2c44382862f0c62129459786ff0686182c30780d5024215c42d2858f0aa6084c09283250986087410d809502870a542bd40798286309c0a181f100f2147407f8a570e7e30e20a1c11300f214740fb84a5092e139c58c84d70c3e188c07f8ad7141a1834305860909c6172c2c78a5b0b9a10440cd819915c60bcc17e82fb06260c5c290834304e209fc2ae84c70e22086c0a183c086c307dc26b8c2917da18341b0860a857b0bd42058c17029b2d5c1b540798a3a053415e8c270d3a07c460a874317da1bac07e8133025e045403c86210296051c02e833f03db07b4189462184be083215ec51d029a07c461381130602125c27784a5045a093c5978317068609c4153873f09e2183430585cb0b1e131c261821907ba08341318b370282052c099812f0d6610cc1e0414d82262c6424b84a5097e1c24312862106022cbc18b8343054e1be4306860b0b96163c26184c707ba08641068209028207f415e8719026604bc5c6805d06360cac0a6817d0e020f84388471986020c5c13886210c4a04446068bc1182209ec20483c10e211bae4fb8bec822711140fb87190fa604dc08987590e82182452d86eb11321ca2089c4a503ee30a45f6860901fa296c08986eb01021ca238cc4450a3a1c643a88c4d0f711c66222851d0f7207dc38c819516aa2b5a626c0ff17d9312e1ee8c4697671604278436195c60d842f047b9888a312c28e87b9094a1c641808bb30ea322643a84bb3832e) (q (ReplayFast.packedGroup 6 0xde455443678ede01f420887c106ce1e9459e82b30c122aac1e4879507a21ebc17a836b07eb03f41f8ca651646094408843d1962201f21e4c367095601f420887c101fe07dc0dc8b110f5d0d9e3f6850f00f90b3636b86d508660b321b0c6d70daa0902166c14f0fb909d627584e909361f7421b8a610e4d08e627b87a4846f11143f541b985ea184402182370c12103c2784113895a09d203ec2390f6e11143eb8113056e2fc43d6807d0f0e0b343e7879f03721c5c1218b150f962bbc2ff85d1076214341ef87d0859b08e43db8301088a1f5c08982390f6e1af435d8a591356040c08385a084d710dc2254239847211143eb4239837201f43c380ff00fa1e1c3b481f70e2e090c0ca82351522180c57782cd0f9506e622287d701022264089874f03721edc6078b2d056e2fc415281f1965e2e3408b41b9888a1f5c35d86bd029e1f2c21983af00fa1e1c1e8879e83470ed41d983fc8227068c21b871708661f2c216836702261f420d1c07d0f0e06e4121871707921f641b387d103721da4255807d0f0e090c38b87cb075e126c61381a30e9e0d843db41a3887a01f43c386bd0d76309c0f882b703461d3a0dcc7d904720d9c3e887d900fa1e1c1bb81b90bee292413584f0837301f43c381950e2e065c0dc874e86ef13cc1bb847d16e50dde278847709e50d9e3ec8769089210c403e878709ae07dc25584f10c1a182c3048a5b11361c5c1bb87b707921f2c1d7849b15c60bcc5ba836687931af435d814e86ef01f43c38449095613c43048a5b11361c5c03e8787095610c435e86bb029e1f2c1d7849b06c20d9e44c874e84d712ac3b441b983722bbc3e5423988a61e7a0a3c3db07aa09ac5f140c9833a051a03ec23900fa1f641248b2280fb01f438b8239047e1d3c3b480c90f9e2a1c3cf40c984721da4255823f0e9e1154269807d0e2e064c5cf86bd0d7603243e583af086a0d9c306860b0b9610542b882b103f614b455887ad08460ddc1fa83c907ae12241f843f5960a05740c0820687e308e43b480d503f62ac40d4807d0e2e1f2c21a8b9f0d7a1aec1ee83c7040e0864109847d077a09c413785a7003d0f1e0c4815086ef08e43b481fb0d761af429687ad01aa0d9c30585a5095613bc140832705ea1edc1c48376819308e411f874f00fa1c5c35e86bb06ce18342b481fb0a5a0c3426a823903f62ac40d48423083a1aec35e8b9f047e0fc41e38a6f160a0fd41eb848904d2032400f44d58fa22d7c3cf4239847204243db423984721f6412485ae8473111403e87170fae10dc35d86bd0202041426a85af0472091c3b4874f0956064c27a860d041616cc0a487cb075e30743cf45b3803e0cfc2d98b708b5f07ec35e86bb02020414100801f0b5e0cfc2d9c27b062d16be100807d16e10d9e27b879e84eb113c54b41d385660d9a0a3c46103a501f622386bd0d762be4082810103f60684532820b028e052c00f833f062e0c4c13a80fb00fa01722d6c067003d169e5b78ba6854729f41ed82a307a9162e2278bea8b07115c0428adc87a3135c1e8419b8942066a1b2c0ff169612141b244e7848616fc5698aee87a303fc15983d109cd10be07f82b30a9e10bc273c5870b6e160a217c129010a115c159819709ae0ebc2b4859b07a2139c0e381c90eba10bc0b582db0bf5153e07f82b314f2153c5558a5b0b070dac24285f284e7128c141844f04e5157625185f489cf0ebc2734523856e0e241b7427387c209ca290c77100161e5a273c4350bd9138e278845308aa1cb2262c0ed025a2b0c10f4495893e2efc5b28a5c840703f410143d1832e3072068c3d1042e0a0406844698b4e0c9a225c1950486302a221c3df07610c8e26b81f701aa12c4191442b81aa160a206cabf14ee2932151c2a303121002201c13704c50a661f283df0fc503c614c877f06021374336867114da041c0818a9f01e2100c24a8439165e0cb418b8a47041209f4113835a88070a643bf8a6d020e040c180866d0ce216820ccc5a1033107c60f88a5686c7171c5508b6d154616e423b840316150a660788783088a1e441bc836305320e7e12c8a2685330d740788783088a1e441bc836313b20a64481811b023a26744c080bf18590a660788783088a1e441b18379053217dc55f811101fa2a841b2879305ea1dec08b84b9166202221b1c0f10f060de414c85f7157e29241cf847b08ee125c1b1878f081a142c2788792873f03c43c1835d170a1e34169877685331d7c3c4860704fe0a642728b4108621bcc3c6808108de0b1214cc497164e1e3a078c66f0cd60e3428b850f0a3614743c887930f1e1e342188449093e125c5df860d0c1616542c7813708220e7c23384c3098a11a4612829902ee03c405284050b5d10461808b2f07422af2202c31b07150efe1608318873f0f741f386070f110d7e16e8431072e17e4272434986f21d7a188c59b05ad0bf6153802d007202ac0c542fb8432299217bc0fd16710ba605d8530837306740f481b882e313740b84267855e2e2a10dc49b1775084624c83be83d716540a6419b885e0f9c52e85db029b112c16e846681672264386404d83ee2baa021ca5b15560532005cad703ee182452d804d032a010c059800b071a111425285cd097e135c0f584350932066a0f5c2cd0f7901363048a5b0086099c05984450e1e013407f858a809b) (ReplayFast.packedGroup 6 0x71409c8087173214cc2a2400185520004049809709b20b0421e87fe80030ecc154842708320ee4003853b0a862fa426c82c1087a1ffc02f8087037a200c1e380010ff5017e0e181c5078a1ff2003c549031a001c02f84d9058203343f9418d831a021c2a08a8300e61364160846f0a920ecc15483b515fa200460487f289b3109424883b307722c941e3820a88e312441dc843d09aa06d4105418d83860f140c68877038a220412a8894887b0ecc1da843c831b06340e183c510e609441f9418d838a0634238887d09b2094443d44d98a923024413418d87660aa41da818d04b221f2142c3b3076a218c15282c10ff2008402f809300e614ec29b853f010e070c14283c510b2071442d843d88e20632142c5490b2200c4434829510422e0c41a828510ba03a40bd852e850b10d44348295050210f4142831b154d135e2478ac089ab109420c82c889a7109416c8b25076612441dc8b70898b0cbc1c140bf876a0a2a014c03b017e00a21fbc4c907ed12be2478312894f00ec01f833c8397072c03e422185560d6a0e5c3b3076a1f1a0abc0e5041e055c11085650af900a61dc83b7005216b20bfc17f03962aca24ac1cd16050ab62478316831f063c26782ac88ef00d40b7852482af05b410781568897033c01b82950ed510f64308859079621a221ac3b5077224da207c4270922103a1b9c3b307720dca216c3b3076a063c15483fc88571fe442d81b110ad10760de81508667228c1c9889e851b0ed41db83330519103e5c88ab087eb132418943f3892208221ecc0a109890f46053805c8793106426c43c583062aca02ac3b3076a015402983fa86e706140a8436790d221ac42d4361800e301a1a0c0bf10dd0c865e4887886130aac17842ad855a068a11bc02b061107ae1558ade8337066c0f585170ccd066e0f586670696198433b83430cc6066c3328321046e19d219cca3912060b3c519432183d60d4c33341eb83d6111433b41eb83d619940cdc19b0871072625c8307039107ae3308379071a066c01f803b06860acc0f5839705ba19cc187867908a616345578aad0cc610cc3348c4101e21134253860b0b1e287c3038b070ce90c3e023804b0a120d6c13dc4b905fe07220f5c2b3007e00ec2e185c1155629240f785a914d60bcc331867909720d020cdc66103360e84333834303d60d9c33b830f08f611dc1a783390cc60d841cb85c50b821694524832115aa0a0c13d43678a2607aa187c1eb03360e8418783618882199c022804b06f2199415b83c504fe0bc4161430f86860e8433381eb03360c3c3008529072e0ce616e83c50ce50c3e27284310a3219ca13dc679047203c20f5c675033607ac24b843f0ced07ae33a819b0686181c1ee81eb0cf209d624f8597059907ae024804b047214341ff419b8742011401f803d0092012c1a1866903360bc40f586770a0a2fe42888679188a19d40788499093e0b341f0859683d719a424d803f007a0d0c0f5867904f609d433a849f059a182c2c784c307ba0f845ff80f084f70e841c441eb8cd201141d0804b03360bc416c8509047203c424d83a10cce011c02583430cea0d6c25083e106fe130c33285f106f229a20cdc6690742199c023804b0686066c33b849b03d619d41ad827b0bfa17dc2c78a49059a19e411c80f109421792166c453161909ee334849b002a01243af83790cca0dfc596867902a2127c617860b0b1e2a2426341eb83d6142413ac3a1157107ae334819b0cee0e84333803f007a19cc285867903d603c425984c907b107ae219844d07be07ac306419b874209d433c83430cce19a411c80f10a0a140c339819b0ce909d633483430a2619d424a85150ce508de17a82370cf208e40788283089e162c2ee8ba50cd108e622e84b7183508de24b84a305ea00fc01e8453153a182c2d2858f0642130c14183dd01e231143038673092a19a20f8c3f31841072601d803f0681053e01f8be6809f013c3ca814f06c21f020ccc1770bf5013e0a787c103920c1c0278367071a1b5c36a827514da041c0818a9f0331072611b814f0f820c041b3838d03921824293823904861c9c5978317054e02040f84239829e1f045778b150fb9072602787ed0f5e2b543d2404f8472013a068cac7061e0722027c14f0f82013c3ab819701a20dfc3d7827b0f4903463d280d10f5e013c3ab819704f702143b7822f83ee10aa068c04f0eae1e9422b822f029e1f0425c876f03ee2a3c2c385850ba215c40688b9504f60a043ab876f151e16242a985870b3615a43d28af7010a160c53c8253024a083c2ef427b89720c1c19c40d1829e1f0418387e5095e0554068422f845e013c3ab814f0f820d9c1c6837f09fe1e9404288cf152a02344cb80a903b226141ca8998845f053c3e082b7029e0dcc3e0404f845e1dbc0a787c104ea0dfc3d784ff01aa2aec41e85070fd6013c58a872709ce1f7213ac14f08721f0211cc0fd045f053c53687c081eb03d406c414f888a0d9c3f5838d0dae1b540a7822f0f2a08e40fd8249047a04040828201003e2954213841d14ca2dc45948a71044a09ec3b689ab17fa0c5425c8b9284730d9c1bc87ed04720fd42e3422f8fd6053c3938243032a0d9c1bc82750bee2afc53b822f090a07bc3d2414f829e03f457c80ff0f29053e3f582cd06ce0de436b86d5029e1f7424d865906ce)))) (q (q (ReplayFast.packedGroup 6 0x3ec20f84190136019423a82ad084a0b24153802d076a2204456817900fe0cdc43b803500ee0a5444f85eb0696072a03bc00100c2106421282c90082039c043805f10a200a4420406f899a12ba032c4af055a0194267842c80cb0184000804101ce008c15684af054e0ecc1da84c907fa059c0c1828b00ca01dc2a4852f00de0a44604888a80df01bc02040778ab20184000804101ce04b2030c09b0002028c050888080ab02840964041855a0ed414580010136209c050882d00aa20bc148883107260184172856f0ab6167c29a8419084a0b24096804101c6078c40e81c30052207c08d80891015018604d84af104e0ecc1da846308ca0fdc41940558002026c15684af104e02841d983b905821fcc0308833031e20a40768055025a155c5418077035a06c41e3882280ab0ab42578055054e0e345bd4061855a0b043f98021000200dc04d88270142107c21383b502f20a540308829086a02dc41280ad05da0f2c0ea880b17d2071429d874b025214ba030c09b055a209c0bc82c10fe6008400080a101da2f6c29d8be900c2202c5fd881e816f0a5404d82ad095e209c0bc82c10fe6000401b80a1024e00b407d80b7101600e40f58187104606c42f1810f01c60d0440e40b7855a12bc15380fb005a0cdc41283cb0fe6026c413841f084e0ed40418be9038a075429d86490ac601745cc81870272208a04dc2ad095e0a9c01684250832032c16480b7087a03ac41980bf105a026c0bd816f10522f7c412409b800203ac15684af02be20a407680cb0fe6026c01082a708321094164843d1066033401b814282bf000406582ad095e03ac3f9809b00420a9c20c8425059210f441980b7005a0bf40c5880b007600bc01f8be9103a20b429d80e3171103ae15684af01960004075809b012a1fc417e83f281d7057c075800082bf0ab406583b502e6057c0c0828b100906060b9815f0002106421280cb0592037c5f4817f895e0ab41da817f05162fec427417f90222f1440c4173855a12bc1538419084a032c164843d0002202406f8be902d321545fd881a82bf00dc00080e700460a540af852502cb151c067415f88320ab4257842501960b2405b82a7005a05ec0ba816f02be20045ef87fc82bf0ab425782a70832109406582c9087a00045f48b4d035a0dcc0b4817f101d03ae07380cd0a7102fe05f82ac81bf026c5be8b6100c103361c68419055a12bc21280cb059202dc153847305e1032e1dc83b3036a124410540b985222b12055c295158902a6067854717b902761d983b9179606d40b4408b884e0ecc20c83b9083a21b2043c0bd0a610156177805480d3028404d87fe80cb00dc01a8874804b02a4012808a80c7212414a883e804b019403481148003021c000400987520c4a000c001055a123c40680090552018c03a8025019a0c4a03ac4cb0859018e1d98470804b0ab4000880d00120aa4247802507ea068a012c85d10b605dc43180a5104203a401183b7055200e4016842508320ee40c1818910b2215c01a84d710ca0b24032801f0172032c2a5854d158a05cc4cf820f051a20d2004c025001211cc15280ad091e0c4c1d382f080130b0403a8857091e10ac0048312804b21a4431829b1042018c3fc809f013a009407480eb10ba0bf4432402580ea215c0bf8859006a21a40ba80250a4a2a0c0558061109502ae055849510bd027643180630ff2027c4108869053601d442b8175007200b420f842708320d9c23a842b037618c40878341106a03842f14063904200e401683b9076e019400f80b9013a037c07480e101d6217441a8865054e0bf4266885b06ce018c1c6835b065e219a04ec863013a029442d8089039a217a04ec86900ea215c0ba88630536027401c83b7077200b4032801f017214c4410409d891e00dc0198861106a0a7c146831280eb0fcc03a83b30772061c0a88425164901d601c802d091e0a9405683f3030e017407d831280131fe4016815f0a9614f42b0807700ea0274004885b180a0bf442e415f904200e45c188350682043a066c2c1054a10f406687f910b602740c7882110ba03a45bf8076819b0ecc1dc81ad078e10aa031c86310d20a6c05282e50b3a15240664001855a0004031808784be0fca031c3b505162184167886310ce0b043fc8be90a76152424788210626043c5c18bd51069000615683b50002018c145886080c70ab403182c1017e20145f4853b0a9220b4449825100df30244444063855a13640318425091e109c24883b3076a02fc453882d09aa043404083c906ea2244558808700de1e8c07882430df9021e3d086fb04861dd2037c0230536026401883df07c60b8c07080eb107e228445283a30989018e1da80078516227a000c2ad09a60a14000800704b22252003c00717d214ec2a4806300de09644158c09110d01be12d825110f9018e0038be90a6e14fc5bc81c30a7615245418093004200c404183b507720714031832102be06044478c091065018e160848f076a0ee414a81790a4a018c02f80e9062604545e78837182620ea031c3b5077205944124007858200c4404829504c21ffc04b8179000e018c0798a4480c70b043fa87f300bf03841744007854a0b0401687f7000e047c3fa40078fee018c0bc8097052a02d4018808300761a84079806f01721fcc29880e910020cdc0c387fd0ff6) (q (ReplayFast.packedGroup 6 0x40c61585f7157e29dc090824b09fe1ba437689fd151e1c2c07e84288243143428387210a161c7c24b8103185617fc2ca8b490e3a048438186fb029a0f9438d845d176a0b4c38541218a1a141c390850b0e3e125c081871d068a06f2081c5070e42142c38f84970a1a1c74315837902421c2c52c82b70872041c08186fb17e213f427d8703068a179c38d82a302be082a0dcc1b917461c2a0dec35f0df506e628387210a161c7c24b850d0e3a0b4c37d414586f20236222872080a7023c046801700a60572090c37906021c2a066c1770af500a60fd8b71041605145cf80fd14ca18ac01484df03721c7c066822b0e061bb425484450e422db4388812106a6049c18c8117031709f40c541b983f62dc424f84f5037218220ddc4970c16163c24f82f306262c3c53241b995562e7c07e81090e160dac15986fa836b124c52341b194ca094c52a41a3869e0d2c03e418f8c1e2a8c3078aa50346063c22981ad888a1e9a0d1c60f0c020de45ae418f8c1e2a8c28a860f08a615ac3b0418d831a27241c789c6831b0e441ca8a2c830310cc0c0418b80fe01720c1c0d5049a13e20c0c49b078105fe2568283089e0acc17a859905a100a6014840e829f00a40a7417580520a1a0b9c02905cd05a6014827882cb00a4120416180522ca20afc0290b41055e01482b4828f00a419f401f8052007a02ec02900b902e601b80b8828705b40ab413983f608da087c4a9037103de24c827281df10840a340c98496032206fc24b01bd021e17f808681d70dfc0e440df833a181205cc0a30171033625a8bb6817f11342b58656816f12ec60d409d85fe0d3c1894073813a01cc15b80b7156a1b2a05bc09d088a1b9c03982b7165a2fbc31d80fd0212139c33c40ad888a147a04ec09d015a01cc15b8bef02122cb407e8445016e147c21d82c304e202fc364862b09da19a205fc0bf019719dc371800b0cbd02fe219849b007e00f427b860d0b960ef41ee8c45017e139c0cd8b2e817f18cc1f0862c816f0c0455e8087071102b604e80730d0202b42228688815b0c0453680fd16562cb433084e70c3501e601f803b060e01e204ec073056e2ad2043c03f00760d3c03cc4b5067901de07780ed098d01ce1c3807300ee1a7433f82b300f201d427b860b0c12163c5558087007e00ec08e809b92ea0b3c4bc40878d3a00fc01e803900762384466811906d611ec23f82f50d1e0cec50f834300fa1d8c32a4079807e00e4043407780f200fc01c8077007200ec33e868906f2240c4c0811d073e276203cc5150a26026c21f8687093e1a14024804b0d02100403c83e71481026e01f803900ef01bc03b808b80ea021e12c89bc80ef00e401d839311fe04744bc4075807e00e44e888dd059e272a039c3870d821ac4345806f06f21114373406f807e00e419c406989be07ec5dc4065838a279a016c589152216e43018369080e13aa015c02904122e9c24985a0805300b4014802a80c711640f8406184860dda02fc03300bd0106567841306c900d608f894c8053124c18b400789120c5a002c4ab03ee06e2000c2ad0002026c002806905820182002c001000a0104073809b0052001c01a8b7f00c900d60b3817902ea022a014c005008212bc000802901be201c5e28804805300040028419084a0b240bf811d055a12bc1538029114a0a344234029978a20fc5ea884e800f00042578005000e106421282c90082039c01180370502149414a802901be019429d8549170600d442a88b317aa018a032c001095e010420c8425059200a406f8be902d200d61d983b500c900a61d983b500ca2022002c005071a000402080e701360ab425782a7058200d407b828d00520ccc0378037000e2df42bc854b00ea0e4c44088ab065e01cc1ad888b097e05dc1114075855a12bc0208001058200d4014806f16fa152c00282a7051a0ccc01b80f70076039c011802d11520a4408d8ac5102a059c1e84035855a0b0400280010082039c011809b095e00d42a580771152220c4228033115e2f141998291158a05e40bb88b100ea223203bc2ad058200d42a6857f0a960014000804101ce026c2578393110221044558033178a0ccc039888b02ee087c08e8119041e204c44a806f10ee029c5f24073800201040738023055a01d44568087015500d60028041000200d41c98b83108100d60208b831089001e15680410002151c5be8005000e2e0c01a82c100de00a44208393108901be002800110a20e4c4294035895e1fdc3fa8bd5100d001600082ad000a0b0404d80690082039c01a8bdc80cb11bc1fb4035800201040738164800f2a0c2a3836100e5001604d842508320b240308065000a001c456888500de05dc4474007800a026c003803502f605e443d4007855a0ed414d8295000d00d60308041168a0002002c41900ca018421282c9006a021c002806f80ee00dc148806e810f026c1da83b902ce05845e5406f80020104073808700be21540148848800b00d40378291006e12bc07d84190136019403082ad084a0b24000804101ce0a9c016807f066e0274043805f000a2134014883880df00d403784af01f6107c20c809b00ca11d403082ad084a0b24000804101ce0a9c01683b500ee01fc19b81cb10e200141a585eb10fd01de25788a7178a22ca002c02305361194172859d0a92001201ac06f095e) (ReplayFast.packedGroup 6 0x8245d3818909260fec099800d00ba042c11c852281f706d4189402380460022079c131026a0172011c229148e083424981fd062e0f0c1e340098046118c11380f3055e03ec17f835b026e002408b40fb81e6290c5c3402388c608241068493004503d622f8c1a80472f4418b40038006008c26580f508c606345c380fb02f22eb20c6c4630006008c26580f282f30ea408b414f81d22e6c11140f58046118c0018009899603cc1578b8704ce03ec52f80090292122417f835b074e0ea40888067028e306c2108ab481e70c4c18c849317a2082a055c1ff092601ec0af405587fe08e402e40238006118c104820d09260026189831709922f42001c14f0222045c00180090046015423280f280ab094c4e24023800202ac00184cd01f60024050805508ca05e407a818d0046073c0ef805f051e0d6c08e81e3040a094c50e8897066a28820f1c20b03d62ddc47c41df8002210c4b981eb05420d6c1988bb6827b000407d803d027a051c0f68bd906b612ec53d418d84a624ba07acaff00050156001800901ea06341298055072628a20e7c38d00a906361298a2281eb000c1298932815702ac08b40f384a626fa055c11100ce0c4c181830501e602ac232831305fe002400180f506322c5c12981e3125e06344df8023804605e405080e7089506360c68a2a815700240e7831305fe0c6458b800301ea077c05541ef83de0e4c1ca8a3e83df28ec1c88a3683bf094c0ef8a25072a0e4451d41e384a624bc02a8949138e0a744e780bb063a2b920efc25300aa24ca079c03d01e5073e05080a513a5070601888ca830f2c5c144826d062d053e12f8002825b04744c140f382d2007c09e820a816b047448640ab8abe275c4e6829303c500262318009016a02ac18480b9816a30ec18c40ab826e002600181170162002415580fb01e6124c303808104162dc40c3801500b901c600480fb05560e9c2668bab01e500261df8116800701c405c84650006002412c8a0280e302e42328003001224ac0118179136a0c2c07380cf0a9601c450481eb041101c601b80aa801301c405a846300120c2406bc2bd0625015607380cf15020152004c0d7025a0af4004412d81721194001892b071a26d418580a881af0eac03840a981ce02a2038c209092603ca001c0b902f2085c07480cf0a9a15fc11184bf0ace07bc1048493025a11940ed8463062607b40e780030122025c0ef82f100e2035c0a781c1041e09644f241c184b225a2038c111137623641228b0309c207c2001c0b9025a085c1048493062e05e407480cf0a9a15fc11183ed0a9614f42a3802308ca07045628477006e000c10f80f30582035c0a788b912a206cc038421f8412087c06b814f12a5087e0f589c6839f05e40f780e9041a11940ed81371622044420183a7157625240e0820f012e268c46c81cf1609085e05c84650412124c0968217062e08ac10f811704b224bc08b81330412124c0f6846305e108ae1048493062e044408a82c104b224ba10fc10d0582246210bc209092604dc48c83a7062504b607680a1017205e409682170383033c02f854d07da070210bc4650412124c09380f3024e045c08e8b77118904b60938111041207d407680a1017205e407e812d0046033c0f7854b0a9a151c2bf8223094a0fb423b8ac50062085c2ba8553024904b61048493024e02e4232812d01e6243a096c20909262e9c11540f3822e0b0418b40b981e608245d38493017226e449680a101ce033c2a38557025a08ac4b18119023a26544788bfb14160e4c50740b9841203cc10f823701ca05dc2498117062e07ac1608241004607bc5c1820f0a9626a44f580b913dd090648d893512720e4c0bb891f1236083c1ec423781e60444079811702ee03cc11b80e9019e152c011820909260c4c18b81eb179e253c4bb80b9058225ea0f5c03f03d508de1048493174e244c115ca8d0625087e07982090916083401e8a8514f60f4c0f5c11703d604420f8c2630496147a0f5c49300ce0c5c134816881e703cc0a7c03d026604bc104820d14f6122c2498a8502fa0f4c02e814f053e0c52079c0f304b2281a079c1eb03b605ac07981ef041e09644f440f384b224ca06bc0f3174e035a0f7c0e9173a033a0f5c12f174e035c12c897083c7246c02f894e82d7078c0f5817902d6278a0f5c1e313be05bc4f841e382da05ec0bb89e0839b05ec61141838952060a0e5c3450ba900d60e48035023223320e4c989006a23720dec0e301c224520ddc0e90a61065613b801e81a3055414180d0832710dc0c984d10566115c0ca84150b6e17fc0f7847b1681065624184791515001607f800480c3065403041b98b9e2ada068c08508ae2b1c068857308260c4201ac11b0069069e46c89a3038a26b20b2c195187d05160938398817b02f405d893a824324fc08e88d28207069c5b8408d81fe0d8a014c08d02061c8c376862b00521c2c0b286f10016051438f40298052040c391862b02420de438f85190e3a2d24224852b01fa08a4015807b022900a608187230dda18ac388851b0e3e002c37881650e1606e438182f5005106e65888710829b07f40a841458c5629b408382290055048637681030e46051425584970bae294455080fd02061c8c00586f1047e1ba40dd8ab68207040c28787108207141c286850b0e421c7c24b81b90de2))) (q (q (ReplayFast.packedGroup 6 0x1bc1bc86d10dba0a0c1878a2f071e28d2069c27b01a61a3a071c4b917a5034e11c86b7007200fc01d809b05660a0c47d811f177a16dc2e883b107ba034c30386b481a708e435b83b10776110c03e85090d7102561bc833880eb01cc22280d3048a09040ad81a1071a00fc017803900761a6c309809b026e01d41d681c1012a038c1a18697092e127c166860b0b1e131c261817b07ba181c34883e90af5056e0698241007e00e401d809b02b6093628e80030dc1091601c803f00760904373809b00e6068434c815b856600fc01c803b15aa0bd43048aab06d600d408f83a91201034e22280d308721aba09dc2830da1034e069821f069601ca069c0730482134401f803d007200ec21c86b10c2a1a3456a84a90c16026c06980d5026e0eb403a834306a6025408e86ab102e238447d849704ea0c7c0ad813b15c50906120867f0a3a000c3424241871a01ca0ddc69501d61aa20d0c34b043d06161f2803d02aa27a2055c4b7015505ce21983e1040d03b60478c34814303b405080cc813326fc04c8968817b02f40dd41319322257c08f88ec8137026c46640f383422a4c2d88185010215b409880f302e609f41624237823a269a115c4b707b5010e02185a284530de40fb819715b211ec1bc80ff081a17cc2fb858909ca16e42038ace84472c5439a421f80762b32061c0c301b901061bc8040840f125c58041cd960a081a0c5c1cd142d0006000818a814b0004052406d800201b20b8c00102e1086e000876c818f0004063421780022eda061c00101850816000832883df07bc02741e1890a07820f8c8ed11be083c46441ef8f8a1d94005878083d7035455d894c83c72cd44ea40c181820c320f0c4ad08d1039e0ff80e680c310dc03041df808a012c178407d80fa1ad41f086b683af0c045708b2e831713740f04065831601920eac2ff062d048625d8120839f0f941f38752839b286418e896680bf0a9402f41458686051204fc3dd013d0726303802882df0bd40b7409f8c0e027a0e0c3530759027e04f87e68367125c26140a594aa05843b6405983660292028c05900a106f620d842108e9029605281770bc506d647b899b023e25ba060c0c101b9069e47b896f023a270a0bcc31309260c6408b820902f209f403f81b480a30144178418b8316069c1c9838f11b607144d241b5844e01720c5c18b136206d44d641a7834e062c1c889ed038a23f20dac38f135d03be25980ee834b07bc4e989db071e275a0cac153090d06360d2824703ad04f621b813c82eb0e2421c416f889229cc1b5416b8602057e1c4837082a30e4c513414d8faa1e1400587668297260460f899c828710ec15c80e681730a9c05c413f821603ea026c7810e8e01343b2413d886600a2096c379072d009601288e2824305d45e9411b928e047c4c341198232234408e893c8233046c08c88ca81f700d409081c8806b03f401a408d86f20232074c4a10435039e249815e81c325d44c183cb12a9036601f801f028e09a418b40a389922d6204ac0a3012a23fa067c0a1012a23a205dc5d908d5024604889dc81730aac16240b5848603c2057c1c50285019603289f481570f6c5fb813f1355024e0498208814f055c0ca80a68127053410640338066024a033c2bb00cd019603288f48063105c618400d80620032007c447059100260078008815311840ea40a7803e051c137409f85321fa43ed4099823a23ca049c03703810036006890701ca245a048c12d120901c60b3816302d5019e00c89b68063039c0334025931a047c4ac4017802e006c085400d81d2039c07089428013003408540038006009418980810926002408b402588c600c41558025026e017e09982f08063000c0128261183100962b680028047052c112820c8007008c012802308c604dc00180b9004304cc09b83088007008c038826100060c4c249800984be0822001c115179e000c0998137025e097c12c8a6504122e9c24981ed00ba0034039810b0a1630cc5c640038012000c0b382250122024c018809300422394475805f118d024e049809f11c900c64618021804200c45f4853b0a9202644848923124e248407281cc81332e0c06780e912ad024645b88b5118222fc45d809900bd01c6011800900e2097c0a84023822e008c038c049015605e2011c023022d017e14d805e80cf03b4071890a804700240a88227004600e405381b500ba181c5b881ed00360c04044889d1859008e01180910222019c06c800902a208a4011800304a60974038818d09b602d405480b5015e03ec46a8941135a26cc01881bd01760b84298836d02de04f44d040a9815201f205acb6916ce2392054c1cf07de0fb405a80a900be25020e7c9b30152249a0c6c463026b08a405640fb826a23941c988e681b32f3c08840af924a248c1c989148123002408881510046000c1c68b1106a20d5406c818d040a03ec02e8091015e029c12980b501520f320c6c0230416300c5388493031a0c5a0dac039015506361d08c2d057e0dba0a8c20d041207f430381508317062c38989fa83170e541c889f880470c4c249802302f3089410440238012008a09ac11d12b102d648a80b51185008e18984930632045c011818b01f700543038b7080470c4c2498227041100262318009013a008c0408117022a03ec26782af06a60d645328a63041a) (ReplayFast.packedGroup 6 0x1860228009026e005403a800105b200fc01e8011007200ec34c83a50a3a146c59986950d2e11242188bbf0cf618342ca846707ba130404583f90d26094c60080ed0c7d015600a807509de2b2c1c5404780020bac00440458a2e0026037803900760054030807509de0e140318049045a011c0258045001206d407d825104aa019402a8513097e00f404680ff0d32234c087898b127e263c4c981f9015d01be03080030d52146402a406380ca018402a8513002a01d4277838500c601cc03c86650cee066c037407996860152039c0150ca5018e00a806100ea13bc1c2806500aa144c01c803b0956018c34c868d16da0de407e814a80c701d4255801500c213bc1c2806500aa144c000806305b200e401d80d5119a01cc35186d1031e2db41bc852914fd01ce00a806100ea13bc1c2803b01aa25bc01e895502aa01cc33282470c8501ce03a844d0c16169401d801500c213bc1c280d5007a25540aa896f0072019402a8513008e0114024804b0baa0d0c03982470cee00241bc814a80e70054030807509de0e1403280550a26193c037c37901290196030800100aa018c00a807509de00f401d868f0d6e19540328667070a03544aa896f02aa091c32240658caa0054347807500c2001434e4055802a01d4277817500ea005402a8697093e111434c84970d1e13bc00082d90d1a0de458f8b3b073603f40938381023d015603a805500c21a7400082d9008a012c178867f05662ec404d86b680ab018402a84450dc601d42548015008e01cc35585d709362eb43634061802a01d4277817480ab01d400a84ef02ea0d1403a84a900020b6402a83970b82292427a405580aa0d1400a804700020884022804b05e2005403a84ef000200fc1c08a31013601ba02ac34500020b641bc844500ca1a240bf809b0da10056043815b00f2111435f803f0076018419d834300ea000416c803d0026004400a803917a6048424580cb15d2193c02a817b12aa04744704079800203ac030843900f201d403e856b0ca901f603c803f0076018419d834300ea004c00880150c16163c04382ff0346048424f84970366056403e40798002011402582f100ea01e42e185c115562924226809108b202da048c6a30d060de45354079808a0004025803f0076018419d834305b2011c0098011002a00e4024839d025a049c043812108de1aac35180910c0e0f8434f406180ea13bc09d8137070e02fc1a1807902e604ec09b812700ea000416c8ba101fa04240cd8061073a170c2e08a5b14921202030c67f08a613dc030860f0c4a154c0698a790c8902fe597807509de04ec09b838680f304ec09b807509de02fc1c3844500ea2e8403c8109019502fe09d8137088a1afc093807500020b641a1832d073a05ec2e0864f149203d405f417b873a299c5a94173827604dc032413b80020114025815b05e2056c28a813b00ea13bc1c3810902e614640654173810e056c09d807509de0e1c08480fd02e619d4276856d0c6505ce09d815b00ea13bc1c3810901fa2cbc0cd84ed001615b430c415b81d6000209dc00101d601d42778ba1070d047e01c803b01f503ae1d383a5043d018e022803f0096018a071c03f007a2cfa069c19d03d2116c57840b582761a2204ac03f00762604519831d147901d603a824d012a1464032406380c60bc204ac0750002011402580950da60bc404dc03f007a11bc622409580ea1b9436080950a2a1b9c000846f00ea181c34586cb01360d0c1a284bd0d35026e1f08433092e128407b820703661a6c1bc85ef0bd20bfc35885cb0a4e2cac1de8aef0cf209c41218c0f0c75025605680758a1e143403240738d560bd434b406f8d460a0c33e406583be000202ac64f0da2055432f400180ea000404d8003009e142c0394001812a01d4037809b016a00041c1831b008e0114024804b097e138428f8055047201941a180030d9a06ec30384a106f205cc3624065870612fc270851f09f60bfc2534001856e2f8425f84e10a3e2cb427f803d007200040e8825d00c902d600186b880cb2c540324093816a18b2032c0490125000602384bf0096138428f837f06b62cb427f82c7008a012402a84fd0472004400a81f30356000422080d300ca097c04940d38d721adc32a81850c89019601e803900ca06940e7864a813701d4071409580ea01bc04a80d301c61afc25f8047008a012402586dd0a3e08e427f80550da2026c1f28a2281c714340394095812a034e03a850700e50256371850b0129026e16e8688812b01cc03ac00300de01d4277809506ba101428e8b110d2902561d0851d165e1aa203ac50f049901be03a850f00dd022e34a83e50d2d01be03a8239007200f401d806f0d06022c04a86610ca208ec31e815511c208dc4aa4095807600e401f80fb0cfe08e43418047007a004c008804b045a042c075867b0ca203540f580e112f20e540f184c906b5022e11c8683008e011401e80390092012c12c82610a1614340e8868700aa1a1432881850c7901be03a806f012a08e401f8039011623ec47f82dd0a1a06ec14186cc811700e401f803b013604740454095807e00e401d869d01d61a3c04d80d50ca901be03a8445007e00e40378095146a000c187803f0076038c34a4095888a01d403780d3007200fc01d83430676025434c406f8006034c11c803f0072)) (q (ReplayFast.packedGroup 6 0x184277889d06022cbc1a9815f148e041c01a838900cd0186030804f113a030a030c04f018602dc06a84b109ea182c2b88061090a0bec1094061816e013c0578071149e030c25884f50c1615c406a85a500da11540c1832706860a040308b8f07b5018605b84b109ea183c2a980d5084601840d64071896213d430585710c1a174422a80d502aa0f3c5a38215090a13040c1406f816e029400280a709de03541238773071625ba036c0d50962054c10a8219158e07d444e81cc80c3021417b8124803b08b4048804f016e02ac07f80a509ba03f40f281ad167a114c306860b0b3615c4243815300da02ec1a98be100c22c6c15880ef162e293c14182d7026e0072036c38d02d5010e0f281f7045a02dc1a280430122029403680fd14d901b60fb80d5096201b4192806f015e065c1178085035901be1408461008e026c0b285850ae2121c0d68153050608ac527404781aa037c064808302a60494023848680db03542d185ab14b615542bb85f3187e05940928487015e064404d808302a6079c054404385ea072c07f804280b709740154033848e0242012c13d09c9001e09b8007071209644988137004a2e3407c81330016059c25f825904be053c5024025800e04dc1ab80ad054e0aac1578261037a01d2003c0250a1a001a012c1370a162e32003c007021a02e2003c25f04b2000c58982a1055e0a3c02d8261022a001c2308b630049001e09b8259054e29b400383830a0100960f280710112058c01981f1004a01bc09880970179012e1f4821080270204025806d0025032e4b284ff12cd01ee0e28214807f00e401f4031821a00c2032c0b703ca02bc0d68065149d00e6124848b14a6080411e81a90202036401c406582aa1144032403b8e1a1c541bc809a805710ec104802b091a00ec03d846d00db01b408a40c7814e07dc57a4091888a0242039c44500e5030e2228520813f111404f40bf888a1b6205dc4450fa502de22287b0816b11143ef40af888a1d62055c4450fdd029e2228796814b11143e140a1888a1b6a04dc4450e5102560eb811080af2b244e0401d8106046408d401b81b6037402b801d0036057403c409381020452048c5210fdd00b627484eb08f611f4204802d0469022e50084ff13fd021e3868a610f7500be017831280fb089c112800a80f30f6c5f183d480ef1174055403b83fe00ea03ac43b058501ce3e187970a9e1e9a037c929123a083c486406b869a0c4a01bc0370526028201fc249007d019606880d505060782030c0c30dde2e3a02ecc2d018e044202ac4970006013a022c04500060192022c73d00aa017439784a309c6000c39b80550a2a1cec24b80610e6601743978b210e6201140788459068a128c305858f098e0864015817100d629b2032c50d0e6d0116030873300ba1cbc02a804507c2088a030c0030a3a1cda02ec05d088a1cea02ec05d00c21474399406385be2bca030c0610a1a1cf2030c055092e127c00f87310bae0bcc031873500c208c43054063803e1cc42198ae70e59007e26e843914da041c597801f0409018602a82cd0e59015602a805d80061cda02ac5190e71012e0cf81be809328840a889c2808f15c42a840458aba2d942264001800203ca01fc001014900f60008178807700040a140398002029a015c001005500d60008168805f00040b0401f8002039a00ac00102ad004e00081468023000400f400b80020172004c1390003004c00080750012011c339865b0016146c0274001806a00bc01c803d00020b6403a806109520044218801503b60744123803f089213c43068595052e0f74600800900760e9c1d2851b0316024c1f280e101aa197201ac899005d004603a8011005e011400486af1596146c0654015889202ea008c35d00c201d401a8011002619cc002865a802700bc0048137007200ec1238055034d00460178009026e005403a84ef0026004401c803b031a0e2c09f403586ba0124025806100ea00d40b7404b808a0acc344404980ea112401780610952002409b800105b200f40098011007200ec2188a9b0c1a165423581db03a2091c0858048806b002409b8001007200ec1d2803480930e9407d402f80c20114004813700ea000416c802f0d12193c2c08ad50c1a15a42cd80470dba01245af875d0c721abc0848bcc8093011402386dd00960004030868900ea2b54306859b0ad20b6401f803d009219dc0cb8b5f0eba02140e386390d5e0b540ed8081181e02d40db803107ae038c5c0402f80120004175807500c212a400481370002004401c803b00c6185c3258685074a146c56a804f0c16125c2c780ed166600d4042825304ae0d1c47488ef024601d403084a900120e34017803900ee033c066406380ea10c4224800105b201842548a9b0c1a1654233846b0012146c03186870c7a0f940ee80650d05018e004851b00020e9403a843108920b6403084a9153618342ca846707ba11ac2e8806303ba019403786cf0c5a0f9c59b86c280df018401f80390506044c0e288fa80cb002428d800100ea10c422482d900c212a454d860d0b2a119c1ee846b03b600fc01e83d70846019452b863280cb01d4218844900020b6403084a9153618342ca846707ba11ac0ed83e714ae0722031c0090a36000403a843108920b6403084a9153618342ca846707ba19341f386070c8d) (ReplayFast.packedGroup 6 0x240018013001a001400180010016098c006800701ad002e001800d0016097c008800f03b22b240884011954e069a007c25f00790036001800f00060bfc006806b0022045a004c0030011004e129800c802301fc03e400f84be0032002c0050711000602d8000801b00ac000400b8a320002004c51d000100162868003000300040058011001a0d7400b8387143500060028011001e003400483790001004601f800f801600140068011001e1e642fb8a7714961d6c2fb8a77001a00143cc80ff001222642df872a80230034004801900160034004801106f2004c577850f0039004e287800b001a17dc53b8a4b001200441bc874d0a16015444c871504d60792008c00d01fe002c004802d0bee2afc53b81d30082143c3ce400b8036143c0f2801b09b6002400a8243001a0d74008800b0e2a00ec01483490bee2afc53b89fc8017008c22380930102045c099812f04c200c4005801303d9006e004801504860034002872b03ca102c3ea8229003500560048005001a00541bc801f0f32000600087d4803f00fc004800d003300541bc850f0f090056004800d06ba006426d803f002a142c02780550a1e004444c8785004a17f430085a50a5207940e5877d097212f40a2805c802b006401f8045001a00243bc82b30326005437a875f0406024a00cc0050f32006409a8a64803300143cc838d026e2c4400680050f660bd40608018800b0014588800505fe079425584ef0ad6182c2c7801f004205340d183128043002400887c909360bfc1898a6506862c240d1401f83ca0024006856b0c12149c1a484ab16da03f404683f1002900160f28017001a0d74277838509560024002837916da289c07e82590221001600681e50ad6182c2d280170f5600142ea87850686007a00bc00d06ba00440008137081604446168017018a2dc2000c001002206c40fd8102803f00bc0d8400f80122bbc007401580221e2a007c0110fc1003601a800d1746003c0108032801f003415b80210012007c0278497002a079401380370efa09ac3828081001e045a01bc1e501aa007c0278345001a00d400a8a6d157610e401084ff006e25f40ec800700ad00de0068439006a005400f802103ca29b455d804f068a035427f896b157607640038309159202641c98944806b0054006843900420e22019c785004200543d581e5003e013c004800d0f3a0c0424b826b0e2a298418980950f9207b41a180fd01ee061c02380770f99009e5d1800d8042003400f80ac801b07940068035007e1e042fb8a77004e2ebc3864027802a1ea40f2800d006a17f42fb8a77007e01343c08571032a0322006c00d007e1e02006c0090486021c1d7870d0046298400a87a9003e013c01087b5068a1a94353849703ca030406a832305f20034486896b000e028c4a28971025204ac1f483eb0a61003627f825704a609644a6897f12ba2584006819901460fa44c14021803e1044010850f03dd0086208850f0f8a079400f804f001215ac44e874708aa00443dd84330c12149c0fd84a500961d7c1d7860d0b960e34268837b0002082c2de870d0282164c2e9818104ca009a00fc50b0a3600541c48439003e146c3da401f897e00541c6850b0f8a0e140f2856b0c1615c400f8b430f01007e0f280150f52035425881f7090e084c0b6814f0182244200ac01f002a0bfc004821b00d207ec44e849d097212d43df87470f8a013c61480e90065005600f8037007200243c082430e1a136c25c821703fe07f417f801506262c940408021022d00e600f878103ca002401a85f714ee013444d80b2806f007c04e81ee806b0024577803380221eea00ec0110f91006e44c875a80331b7c44e875b0222079407e84b101aa2f1c4b6894b0b6a16ec12b85710b4a15544ad85d5064e049401b807a801f111c007805f0595004652f81490c0e062413f844114860c6418282af002a2ad416580b100160d5402840098032002413f81d4801302d400480a7003a02ec00d80a5017e028400880ab006602bc21781ac8067092c01a4011807202bc01a84ef006600440274039806a002427781c3049d00d6004801d0176006c00c80bf014200d401c8049142a010c0d68021065e0cac12f812704c2032c04580731422284c4f9817701ca0a4403140498012029c00d80a5046602aa01cc039008700d400e80bb003206b4024804316ee045a024c01d061201fc08b404380920cbc195809913820e4c46b4039806a03e400e826104be049c00d80a50012029c07f8011009e02ec00c80a1026606b40108073069a02bc0058af5007207440be820c80732fcc5bb898d132e264445e82db043a016201ac4bd0031004604e80188013006400884b904920022008c01915ea00d4123823f04020404082801104ee075201ac0af015600645a18069149e027c0dc401d9622006200dc01d01fa006c05581ad08a6079427c860914b600d4053816517da026c44c80ae806b042400ec019003a0df400d8c3c803b2b4400c401b835e006657a801d0156143c05d8019014e010c285804e80332274032801d015602dc06a845d015e00e428781ad0036021401a88cd011e014c00c8078806b13fc1c188c915ee30da00ec0b7096213bc01a80af09ea182452d8061014e031c00e85f280c32d0c030403580de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17130 : (runProg 6 (evenMask 217) (s17130,get4 s17130 0) p17130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h47 h64 h78 h90 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s17130 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5986,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1279 121),(R (R Z7694 u47 47) u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2718,Z3878⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z6470,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,Z1765,(R u57 Z2922 57),(R Z4532 u103 103)⟩,⟨⟨(R u78 Z631 78),(R Z7028 u47 47),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u121 (R u106 Z2115 106) 121),Z3263,Z5158⟩,⟨⟨(R u68 Z1004 68),(R (R Z7287 u47 47) u110 110),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2448 u103 103),Z3589,Z5562⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6110 u74 74),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1419 u32 32),(R (R Z7784 u31 31) u47 47),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u117 Z2744 117),Z4162⟩,⟨⟨(R u4 Z351 4),Z6634,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u68 Z1853 68),(R u57 Z3001 57),Z4628⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z7107 u74 74),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,(R Z2210 u47 47),Z3317,Z5181⟩,⟨⟨(R u117 Z1058 117),Z7411,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u128 Z2486 128),Z3696,(R Z5741 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6210,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1498 u94 94),(R (R Z7849 u47 47) u110 110),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u117 (R u102 Z2785 102) 117),Z4222⟩,⟨⟨(R u65 Z427 65),Z6827,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u102 Z1963 102),Z3072,Z4672⟩,⟨⟨Z864,Z7190,Z864,Z864⟩,Z2241,Z3384,(R Z5266 u103 103)⟩,⟨⟨(R Z1128 u94 94),(R (R Z7457 u31 31) u110 110),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2585,Z3758,Z5832⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6322,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u128 (R u96 Z1652 96) 128),(R u117 Z2847 117),(R Z4380 u103 103)⟩,⟨⟨(R u4 Z548 4),(R Z6968 u47 47),(R u4 Z548 4),(R u4 Z548 4)⟩,Z2047,Z3158,Z4720⟩,⟨⟨(R Z967 u91 91),(R Z7245 u47 47),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2313,Z3493,(R (R Z5462 u91 91) u103 103)⟩,⟨⟨(R Z1203 u32 32),Z7576,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2668,Z3837,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6022,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z7712,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R u53 Z2725 53),Z3882⟩,⟨⟨(R Z328 u79 79),Z6506,(R Z328 u79 79),(R Z328 u79 79)⟩,(R Z1813 u103 103),(R u121 Z2937 121),(R Z4548 u103 103)⟩,⟨⟨(R u78 Z635 78),(R Z7041 u74 74),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u121 Z2123 121),(R u128 Z3295 128),Z5165⟩,⟨⟨(R u68 Z1012 68),(R Z7304 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2452 u79 79) u103 103),Z3595,Z5572⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6126 u74 74),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z7792 u31 31) u110 110),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u117 Z2751 117),Z4167⟩,⟨⟨(R u68 Z365 68),(R Z6658 u110 110),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u68 Z1860 68),(R u57 Z3011 57),Z4636⟩,⟨⟨(R u15 Z765 15),(R (R Z7119 u31 31) u74 74),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2216,Z3337,Z5188⟩,⟨⟨(R u117 Z1069 117),Z7421,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u128 Z2499 128),Z3722,Z5792⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6226,(R u68 Z162 68),(R u68 Z162 68)⟩,(R u96 Z1583 96),(R u53 Z2808 53),Z4236⟩,⟨⟨(R Z436 u74 74),(R Z6908 u31 31),(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R u102 Z1974 102) u110 110),(R u128 Z3095 128),Z4688⟩,⟨⟨(R u90 Z899 90),Z7196,(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z2264 u42 42),Z3415,Z5290⟩,⟨⟨(R Z1155 u31 31),(R Z7470 u110 110),(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R Z2611 u122 122),Z3763,Z5839⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6342,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u65 Z1689 65),(R Z2881 u64 64),Z4400⟩,⟨⟨(R u4 Z560 4),(R Z6979 u47 47),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u102 Z2068 102),(R Z3181 u64 64),Z5067⟩,⟨⟨(R u4 Z973 4),(R Z7259 u31 31),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2320,Z3540,(R Z5491 u91 91)⟩,⟨⟨Z1212,(R Z7603 u31 31),Z1212,Z1212⟩,Z2680,Z3859,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1363 u31 31),(R (R Z7734 u31 31) u94 94),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u53 Z2732 53),Z3886⟩,⟨⟨Z334,(R Z6542 u94 94),Z334,Z334⟩,(R u4 Z1825 4),(R u121 Z2943 121),Z4600⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R Z7050 u47 47) u74 74),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),(R u128 Z3301 128),Z5172⟩,⟨⟨Z1023,(R Z7344 u31 31),Z1023,Z1023⟩,Z2467,Z3620,Z5579⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z6154 u74 74) u110 110),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1470 u31 31),(R Z7824 u47 47),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2755 53),Z4175⟩,⟨⟨(R u68 Z373 68),(R Z6694 u110 110),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1871,(R u57 Z3015 57),Z4648⟩,⟨⟨(R u78 Z797 78),(R (R (R Z7142 u31 31) u47 47) u74 74),(R u78 Z797 78),(R u78 Z797 78)⟩,Z2223,Z3355,Z5227⟩,⟨⟨Z1088,(R Z7430 u110 110),Z1088,Z1088⟩,(R u57 (R u53 Z2518 53) 57),Z3733,Z5812⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6270,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u96 Z1638 96),(R u53 Z2819 53),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨Z493,Z6925,Z493,Z493⟩,(R Z1998 u47 47),(R u57 (R u53 Z3110 53) 57),Z4704⟩,⟨⟨Z913,(R Z7217 u94 94),Z913,Z913⟩,(R u106 Z2279 106),Z3463,Z5296⟩,⟨⟨Z1176,(R Z7476 u47 47),Z1176,Z1176⟩,Z2639,Z3789,Z5847⟩⟩,⟨⟨⟨(R Z249 u14 14),Z6402,(R Z249 u14 14),(R Z249 u14 14)⟩,Z1712,Z2904,Z4404⟩,⟨⟨(R u4 Z566 4),Z6990,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z2081 u103 103),(R (R Z3232 u47 47) u64 64),Z5109⟩,⟨⟨(R u4 Z982 4),(R Z7263 u31 31),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2344 u110 110),Z3575,(R Z5504 u91 91)⟩,⟨⟨(R u96 Z1223 96),Z7641,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2693,Z3863,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6090 u47 47),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1394,(R (R Z7760 u47 47) u94 94),Z1394,Z1394⟩,(R u117 Z2738 117),(R Z4132 u91 91)⟩,⟨⟨(R u4 Z341 4),(R (R Z6589 u31 31) u47 47),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1836 4),(R u57 Z2948 57),Z4616⟩,⟨⟨(R u15 Z706 15),(R Z7076 u74 74),(R u15 Z706 15),(R u15 Z706 15)⟩,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R u128 (R u96 Z3308 96) 128),Z5176⟩,⟨⟨(R u53 Z1041 53),(R Z7365 u31 31),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R (R Z2477 u47 47) u64 64),Z3683,Z5583⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6186,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1485,(R (R Z7837 u47 47) u110 110),Z1485,Z1485⟩,(R u117 Z2780 117),Z4184⟩,⟨⟨Z387,Z6751,Z387,Z387⟩,(R u117 (R u102 Z1907 102) 117),(R u121 Z3037 121),Z4660⟩,⟨⟨(R u1 Z814 1),(R (R Z7168 u74 74) u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2236,Z3373,Z5232⟩,⟨⟨(R Z1124 u94 94),Z7442,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 (R u117 Z2551 117) 121),Z3739,Z5821⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6298,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u128 (R u96 Z1642 96) 128),(R u117 Z2833 117),(R Z4354 u91 91)⟩,⟨⟨(R Z543 u91 91),Z6940,(R Z543 u91 91),(R Z543 u91 91)⟩,Z2030,(R u121 (R u117 Z3136 117) 121),Z4713⟩,⟨⟨Z940,(R Z7229 u31 31),Z940,Z940⟩,(R u106 Z2284 106),Z3471,Z5308⟩,⟨⟨Z1180,(R (R Z7483 u47 47) u110 110),Z1180,Z1180⟩,Z2663,Z3826,Z5851⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6442,(R u78 Z262 78),(R u78 Z262 78)⟩,(R u102 Z1744 102),(R u57 Z2916 57),Z4420⟩,⟨⟨(R u68 Z590 68),Z7016,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u57 Z2099 57),(R (R Z3237 u31 31) u47 47),(R Z5141 u103 103)⟩,⟨⟨(R u4 Z989 4),(R Z7280 u47 47),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2351,Z3582,(R Z5538 u103 103)⟩,⟨⟨(R u57 Z1253 57),(R Z7674 u110 110),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2714,Z3874,Z5970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5990 u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u121 Z1280 121),(R Z7699 u31 31),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2721 53),Z3879⟩,⟨⟨Z281,(R Z6478 u110 110),Z281,Z281⟩,Z1782,(R u57 Z2926 57),(R Z4536 u103 103)⟩,⟨⟨(R u78 Z632 78),(R (R Z7031 u47 47) u110 110),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u121 (R u106 Z2117 106) 121),(R u128 Z3291 128),Z5159⟩,⟨⟨(R u68 Z1006 68),(R Z7290 u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R Z2449 u79 79) u103 103),Z3591,Z5567⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6114 u74 74),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z7785 u31 31),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R u117 Z2745 117),Z4163⟩,⟨⟨(R u4 Z352 4),(R Z6638 u110 110),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u68 Z1854 68),(R u57 Z3002 57),Z4632⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z7112 u74 74),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,(R Z2212 u47 47),Z3319,Z5182⟩,⟨⟨(R u117 Z1059 117),Z7417,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2487,Z3718,(R Z5745 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6212,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1509,(R u117 Z2786 117),Z4224⟩,⟨⟨(R u65 Z428 65),(R Z6889 u74 74),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R u102 Z1971 102) u110 110),(R Z3073 u64 64),Z4676⟩,⟨⟨(R Z885 u26 26),Z7191,(R Z885 u26 26),(R Z885 u26 26)⟩,Z2242,Z3385,Z5285⟩,⟨⟨Z1129,(R (R Z7458 u31 31) u47 47),Z1129,Z1129⟩,Z2602,Z3759,Z5833⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6326,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u96 (R Z1653 u94 94) 96),Z2859,Z4388⟩,⟨⟨(R u4 Z551 4),(R Z6973 u31 31),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z2053 u38 38),Z3178,Z4724⟩,⟨⟨(R Z968 u91 91),Z7246,(R Z968 u91 91),(R Z968 u91 91)⟩,(R Z2316 u47 47),Z3501,(R Z5477 u91 91)⟩,⟨⟨(R Z1207 u32 32),Z7586,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2670,Z3840,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6030 u74 74),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z7721,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R u53 Z2726 53),Z3883⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z6510,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R Z1814 u103 103),(R u121 Z2938 121),(R Z4552 u103 103)⟩,⟨⟨(R Z651 u79 79),(R Z7042 u74 74),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u121 Z2125 121),(R u128 (R u96 Z3297 96) 128),Z5166⟩,⟨⟨(R u68 Z1013 68),(R Z7329 u47 47),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R Z2453 u79 79) u103 103),Z3596,Z5573⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z6134 u31 31) u74 74),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u90 Z1436 90),Z7818,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u117 Z2752 117),Z4168⟩,⟨⟨(R u68 Z366 68),(R Z6662 u47 47),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u68 Z1862 68),(R u57 Z3012 57),Z4640⟩,⟨⟨(R u15 Z767 15),(R Z7122 u74 74),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2220,Z3341,Z5189⟩,⟨⟨Z1070,(R Z7425 u31 31),Z1070,Z1070⟩,(R u128 Z2500 128),Z3724,Z5798⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6234,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u96 Z1588 96),(R u53 Z2809 53),Z4240⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z6910,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R (R u102 Z1975 102) u110 110),(R u128 Z3096 128),Z4692⟩,⟨⟨(R u90 Z901 90),(R Z7198 u110 110),(R u90 Z901 90),(R u90 Z901 90)⟩,(R u106 Z2269 106),Z3417,Z5293⟩,⟨⟨Z1161,(R Z7471 u47 47),Z1161,Z1161⟩,Z2623,Z3780,Z5840⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6350,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u65 Z1698 65),(R Z2883 u64 64),Z4401⟩,⟨⟨(R u4 Z561 4),Z6980,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u102 Z2070 102),(R Z3182 u64 64),Z5071⟩,⟨⟨(R u4 Z976 4),(R Z7260 u31 31),(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2321 u47 47),Z3546,(R Z5495 u91 91)⟩,⟨⟨(R u96 Z1217 96),Z7616,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2681,Z3860,Z5869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1364 u31 31),(R (R Z7735 u31 31) u94 94),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u53 Z2735 53),Z3938⟩,⟨⟨(R u4 Z335 4),(R Z6574 u31 31),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1827 4),(R u121 Z2944 121),Z4604⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z7051 u74 74),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R u128 (R u96 Z3303 96) 128),Z5173⟩,⟨⟨(R u53 Z1027 53),(R Z7350 u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2469,Z3635,Z5580⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6162 u74 74),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1471 u31 31),(R (R Z7827 u47 47) u110 110),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2758 53),Z4180⟩,⟨⟨(R u68 Z377 68),(R Z6702 u47 47),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u53 Z1885 53),(R u121 Z3027 121),Z4650⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z7143 u31 31) u74 74),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,Z2224,Z3357,Z5228⟩,⟨⟨Z1090,Z7432,Z1090,Z1090⟩,(R u121 (R u117 Z2538 117) 121),Z3735,Z5813⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6278 u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u128 (R u96 Z1639 96) 128),(R u53 Z2820 53),(R Z4336 u91 91)⟩,⟨⟨(R u15 Z500 15),(R Z6929 u47 47),(R u15 Z500 15),(R u15 Z500 15)⟩,(R Z2001 u47 47),(R u57 (R u53 Z3116 53) 57),Z4708⟩,⟨⟨Z917,Z7221,Z917,Z917⟩,(R u106 Z2280 106),Z3465,Z5298⟩,⟨⟨Z1177,Z7477,Z1177,Z1177⟩,Z2660,Z3803,Z5848⟩⟩,⟨⟨⟨(R (R Z250 u14 14) u38 38),(R Z6414 u31 31),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,(R (R Z1734 u38 38) u42 42),(R u128 Z2905 128),Z4408⟩,⟨⟨(R u68 Z577 68),(R Z7003 u31 31),(R u68 Z577 68),(R u68 Z577 68)⟩,Z2083,(R (R Z3233 u31 31) u64 64),Z5110⟩,⟨⟨(R u4 Z984 4),Z7272,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2345 u110 110),Z3577,(R Z5505 u91 91)⟩,⟨⟨Z1231,(R (R Z7643 u31 31) u94 94),Z1231,Z1231⟩,Z2697,Z3866,(R Z5958 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6094,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1403,(R (R (R Z7763 u47 47) u94 94) u110 110),Z1403,Z1403⟩,(R u117 Z2740 117),(R Z4148 u103 103)⟩,⟨⟨(R u4 Z345 4),(R (R Z6590 u31 31) u47 47),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1837 4),(R u57 Z2951 57),Z4620⟩,⟨⟨(R u15 Z707 15),(R Z7080 u74 74),(R u15 Z707 15),(R u15 Z707 15)⟩,Z2189,(R u128 (R u96 Z3309 96) 128),Z5178⟩,⟨⟨(R u53 Z1043 53),(R (R Z7367 u31 31) u47 47),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R (R Z2478 u47 47) u64 64),Z3684,(R Z5730 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6190,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1495 u94 94),(R Z7838 u110 110),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u117 (R u102 Z2782 102) 117),Z4188⟩,⟨⟨(R u1 Z389 1),Z6752,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u117 Z1914 117),(R u121 Z3039 121),Z4662⟩,⟨⟨(R u1 Z825 1),(R Z7179 u31 31),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2237,Z3375,Z5233⟩,⟨⟨Z1125,(R Z7447 u94 94),Z1125,Z1125⟩,Z2560,Z3741,Z5824⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6302,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u96 Z1649 96),(R u117 Z2836 117),(R Z4356 u91 91)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6941,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,Z2035,(R u121 (R u117 Z3142 117) 121),Z4715⟩,⟨⟨Z941,(R Z7234 u110 110),Z941,Z941⟩,Z2293,Z3475,Z5309⟩,⟨⟨Z1182,(R Z7484 u110 110),Z1182,Z1182⟩,Z2665,Z3828,Z5855⟩⟩,⟨⟨⟨(R u102 (R u78 Z263 78) 102),Z6450,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,(R u106 Z1746 106),(R u57 Z2917 57),(R Z4520 u103 103)⟩,⟨⟨(R u68 Z592 68),(R Z7019 u47 47),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u57 Z2100 57),(R u128 Z3243 128),(R Z5142 u103 103)⟩,⟨⟨(R u4 Z990 4),Z7281,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R Z2370 u14 14) u38 38) u42 42),Z3583,Z5554⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z7678 u110 110),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2715,Z3875,Z5974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6002,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1316 90),(R (R Z7702 u31 31) u47 47),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u53 Z2722 53),Z3880⟩,⟨⟨(R u15 Z301 15),Z6486,(R u15 Z301 15),(R u15 Z301 15)⟩,Z1790,(R u57 Z2928 57),(R Z4540 u103 103)⟩,⟨⟨(R u78 Z633 78),(R Z7034 u47 47),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u121 (R u106 Z2119 106) 121),(R u128 Z3292 128),Z5161⟩,⟨⟨(R u68 Z1008 68),(R Z7298 u31 31),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2450 u79 79),Z3593,Z5568⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6118 u74 74),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z7789 u31 31),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,(R u117 Z2747 117),Z4164⟩,⟨⟨(R u4 Z353 4),(R Z6642 u47 47),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u68 Z1857 68),(R u57 Z3003 57),Z4633⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R Z7114 u74 74) u110 110),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,(R Z2214 u47 47),Z3325,Z5185⟩,⟨⟨(R u117 Z1064 117),Z7418,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u128 Z2488 128),Z3719,(R Z5747 u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6218 u110 110),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R (R Z1526 u14 14) u26 26) u32 32),(R u117 (R u102 Z2787 102) 117),Z4228⟩,⟨⟨(R u65 Z430 65),(R Z6895 u74 74),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R u102 Z1972 102) u110 110),(R Z3074 u64 64),Z4680⟩,⟨⟨(R u90 Z892 90),(R Z7193 u31 31),(R u90 Z892 90),(R u90 Z892 90)⟩,Z2248,Z3388,Z5286⟩,⟨⟨Z1135,(R Z7459 u31 31),Z1135,Z1135⟩,(R Z2607 u122 122),Z3760,Z5834⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6330,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u1 Z1666 1),Z2878,Z4392⟩,⟨⟨(R u4 Z554 4),Z6976,(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z2056 u38 38),(R Z3179 u64 64),Z4728⟩,⟨⟨(R Z969 u91 91),(R (R Z7248 u31 31) u94 94),(R Z969 u91 91),(R Z969 u91 91)⟩,(R Z2318 u47 47),Z3503,(R Z5484 u91 91)⟩,⟨⟨(R Z1208 u32 32),(R Z7599 u31 31),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2671,Z3854,Z5863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z7727 u47 47) u110 110),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,(R u53 Z2728 53),Z3884⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z6518 u110 110),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,Z1815,(R u121 Z2941 121),Z4592⟩,⟨⟨(R u78 Z680 78),(R (R Z7044 u31 31) u74 74),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u121 Z2126 121),(R u128 (R u96 Z3299 96) 128),Z5168⟩,⟨⟨(R u68 Z1015 68),(R Z7334 u31 31),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2454,Z3603,Z5577⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6142 u74 74),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1447,(R Z7819 u110 110),Z1447,Z1447⟩,Z2753,Z4172⟩,⟨⟨(R u68 Z367 68),Z6666,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1863 68),(R u57 Z3013 57),Z4642⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7126 u74 74),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z2221,Z3352,(R Z5224 u103 103)⟩,⟨⟨Z1076,Z7428,Z1076,Z1076⟩,(R Z2502 u110 110),Z3726,Z5799⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6246,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1594,(R u53 Z2817 53),Z4244⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z6914 u47 47),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,(R (R u102 Z1976 102) u110 110),(R u128 Z3097 128),Z4696⟩,⟨⟨(R u90 Z905 90),(R Z7199 u47 47),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u106 Z2270 106),Z3418,Z5294⟩,⟨⟨Z1163,Z7472,Z1163,Z1163⟩,Z2634,Z3784,Z5843⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6354,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u65 Z1700 65),(R u128 Z2893 128),Z4402⟩,⟨⟨(R u4 Z563 4),(R Z6983 u31 31),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u102 Z2071 102),(R (R (R Z3209 u94 94) u110 110) u122 122),(R Z5096 u91 91)⟩,⟨⟨(R u4 Z978 4),(R (R Z7261 u31 31) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2336,Z3547,(R Z5499 u91 91)⟩,⟨⟨(R u96 Z1219 96),Z7618,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2683,Z3861,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6086 u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1366 u31 31),(R (R (R Z7738 u31 31) u47 47) u94 94),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u53 Z2736 53),Z3942⟩,⟨⟨(R u4 Z339 4),(R Z6578 u31 31),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u4 Z1828 4),(R (R u121 Z2945 121) u122 122),Z4608⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R Z7070 u74 74),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R u128 (R u96 Z3305 96) 128),Z5174⟩,⟨⟨(R u53 Z1032 53),Z7351,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2472,Z3641,Z5581⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6174,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1472,(R Z7834 u47 47),Z1472,Z1472⟩,(R u53 Z2760 53),Z4181⟩,⟨⟨(R u68 Z378 68),Z6719,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u117 (R u102 Z1903 102) 117),(R u121 Z3028 121),Z4652⟩,⟨⟨(R u78 Z799 78),(R Z7161 u74 74),(R u78 Z799 78),(R u78 Z799 78)⟩,Z2226,Z3359,Z5229⟩,⟨⟨Z1114,Z7438,Z1114,Z1114⟩,(R u121 (R u117 Z2544 117) 121),Z3737,Z5819⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6286,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u96 Z1640 96),(R u53 Z2821 53),(R Z4344 u91 91)⟩,⟨⟨(R u15 Z512 15),Z6934,(R u15 Z512 15),(R u15 Z512 15)⟩,(R Z2002 u47 47),(R u57 (R u53 Z3122 53) 57),Z4710⟩,⟨⟨Z935,(R Z7224 u47 47),Z935,Z935⟩,(R u106 Z2281 106),Z3467,Z5301⟩,⟨⟨Z1178,(R Z7480 u47 47),Z1178,Z1178⟩,Z2661,Z3806,Z5849⟩⟩,⟨⟨⟨(R (R Z253 u14 14) u38 38),Z6422,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,(R u106 Z1740 106),Z2908,Z4412⟩,⟨⟨(R u68 Z580 68),(R (R Z7005 u31 31) u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u57 Z2095 57),(R (R (R Z3234 u31 31) u47 47) u64 64),Z5111⟩,⟨⟨(R u4 Z986 4),(R Z7275 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2346 u110 110),Z3578,(R Z5536 u103 103)⟩,⟨⟨Z1235,(R (R Z7656 u31 31) u110 110),Z1235,Z1235⟩,Z2703,Z3868,Z5962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6102 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1404,(R Z7776 u31 31),Z1404,Z1404⟩,(R u117 Z2741 117),Z4153⟩,⟨⟨(R u4 Z346 4),(R (R Z6592 u31 31) u47 47),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1838 4),Z2999,Z4624⟩,⟨⟨(R u15 Z710 15),(R (R Z7098 u31 31) u74 74),(R u15 Z710 15),(R u15 Z710 15)⟩,Z2198,(R u128 (R u96 Z3310 96) 128),Z5179⟩,⟨⟨(R u117 Z1053 117),(R (R Z7392 u47 47) u110 110),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2479 u47 47) u64 64),Z3691,(R Z5734 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6198 u31 31),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1496 u94 94),(R (R Z7843 u47 47) u110 110),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u117 Z2783 117),(R Z4212 u103 103)⟩,⟨⟨(R u1 Z392 1),(R Z6770 u31 31),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u117 Z1917 117),(R Z3050 u91 91),Z4664⟩,⟨⟨(R u65 Z840 65),Z7181,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2239,Z3376,Z5234⟩,⟨⟨(R Z1126 u94 94),(R Z7454 u31 31),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2581,Z3745,Z5826⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6306,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u128 (R u96 Z1650 96) 128),(R u117 Z2843 117),(R Z4360 u91 91)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z6943 u47 47),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,Z2038,(R u121 (R u117 Z3148 117) 121),Z4716⟩,⟨⟨(R Z964 u91 91),(R Z7235 u47 47),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2295,Z3488,(R Z5427 u91 91)⟩,⟨⟨Z1186,(R Z7486 u47 47),Z1186,Z1186⟩,Z2666,Z3829,Z5857⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z6458 u31 31),(R u78 Z268 78),(R u78 Z268 78)⟩,(R u106 (R u102 Z1749 102) 106),(R u57 Z2918 57),(R Z4524 u103 103)⟩,⟨⟨Z599,Z7022,Z599,Z599⟩,(R u57 Z2102 57),(R u128 Z3245 128),(R Z5143 u103 103)⟩,⟨⟨(R u68 Z999 68),(R Z7283 u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2428,Z3585,Z5555⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z7682 u47 47) u110 110),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2716,Z3876,Z5978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6018 u47 47),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7703 u31 31),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u53 Z2724 53),Z3881⟩,⟨⟨Z304,(R Z6498 u31 31),Z304,Z304⟩,Z1805,(R u57 Z2929 57),(R Z4544 u103 103)⟩,⟨⟨(R u78 Z634 78),(R Z7038 u74 74),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u121 Z2121 121),(R u128 (R u96 Z3294 96) 128),Z5163⟩,⟨⟨(R u68 Z1010 68),Z7300,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2451 u79 79) u103 103),Z3594,Z5569⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6122 u74 74),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,(R u117 Z2748 117),Z4165⟩,⟨⟨(R u68 Z361 68),Z6646,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u68 Z1859 68),(R u57 Z3010 57),Z4635⟩,⟨⟨Z758,(R Z7116 u74 74),Z758,Z758⟩,(R Z2215 u47 47),Z3331,Z5187⟩,⟨⟨(R u117 Z1067 117),(R Z7420 u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u128 Z2497 128),Z3721,(R Z5748 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6222 u47 47),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u96 Z1581 96),(R u117 (R u102 Z2789 102) 117),Z4232⟩,⟨⟨(R u65 Z431 65),Z6905,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u102 Z1973 102),(R Z3075 u64 64),Z4684⟩,⟨⟨(R u90 Z895 90),Z7195,(R u90 Z895 90),(R u90 Z895 90)⟩,Z2250,Z3413,Z5288⟩,⟨⟨(R Z1153 u31 31),Z7468,(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R Z2608 u122 122),Z3762,Z5838⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6338 u47 47),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u1 Z1668 1),(R Z2880 u64 64),Z4396⟩,⟨⟨(R u4 Z557 4),(R Z6978 u110 110),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u102 Z2067 102),(R Z3180 u64 64),Z4732⟩,⟨⟨Z970,(R (R Z7254 u47 47) u94 94),Z970,Z970⟩,(R Z2319 u47 47),Z3505,(R Z5490 u91 91)⟩,⟨⟨(R u96 Z1210 96),(R (R Z7601 u31 31) u110 110),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2677,Z3858,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,(R Z7728 u110 110),Z1349,Z1349⟩,(R u53 Z2729 53),Z3885⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z6526,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,Z1818,(R u121 Z2942 121),Z4596⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z7047 u74 74),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,(R u121 Z2128 121),(R u128 (R u96 Z3300 96) 128),Z5170⟩,⟨⟨(R u68 Z1016 68),(R Z7340 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2465,Z3613,Z5578⟩⟩,⟨⟨⟨Z88,(R Z6146 u74 74),Z88,Z88⟩,⟨(R Z1469 u31 31),(R Z7820 u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2754 53),Z4173⟩,⟨⟨(R u68 Z372 68),(R (R Z6690 u47 47) u110 110),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1864 68),(R u57 Z3014 57),Z4644⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z7139 u31 31) u74 74),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,Z2222,Z3353,Z5226⟩,⟨⟨Z1087,Z7429,Z1087,Z1087⟩,(R u57 (R u53 Z2512 53) 57),Z3729,Z5811⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6266,(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1605 u79 79) u91 91),(R u53 Z2818 53),Z4248⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z6923 u31 31),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,Z1984,Z3098,Z4700⟩,⟨⟨(R u90 Z908 90),Z7200,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u106 Z2271 106),Z3462,Z5295⟩,⟨⟨Z1172,Z7474,Z1172,Z1172⟩,Z2635,Z3787,Z5844⟩⟩,⟨⟨⟨Z225,Z6394,Z225,Z225⟩,Z1706,(R u128 Z2902 128),Z4403⟩,⟨⟨(R u4 Z564 4),(R Z6989 u47 47),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u102 Z2072 102),Z3211,(R Z5098 u91 91)⟩,⟨⟨(R u4 Z980 4),(R (R Z7262 u31 31) u47 47),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2342 u110 110),Z3550,(R Z5503 u91 91)⟩,⟨⟨(R u96 Z1222 96),Z7621,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2684,Z3862,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6089 u47 47),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1367 u31 31),(R (R Z7751 u47 47) u94 94),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u117 Z2737 117),Z3958⟩,⟨⟨(R u4 Z340 4),(R Z6580 u31 31),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1833 4),(R u57 Z2947 57),Z4612⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R Z7071 u74 74),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R u128 (R u96 Z3306 96) 128),Z5175⟩,⟨⟨(R u53 Z1038 53),(R Z7364 u31 31),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2475 u47 47) u64 64),Z3645,Z5582⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6182,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1473 u31 31),Z7835,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2762 53),Z4183⟩,⟨⟨(R u68 Z379 68),(R Z6736 u74 74),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u117 (R u102 Z1905 102) 117),(R u121 Z3036 121),Z4656⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z7167 u47 47) u74 74) u110 110),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,Z2232,Z3372,Z5231⟩,⟨⟨(R Z1123 u94 94),(R Z7441 u47 47),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3738,Z5820⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6294,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u128 (R u96 Z1641 96) 128),(R u53 Z2822 53),(R Z4352 u91 91)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z6937 u31 31),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R Z2003 u47 47),(R u57 (R u53 Z3123 53) 57),Z4712⟩,⟨⟨Z938,Z7227,Z938,Z938⟩,(R u106 Z2282 106),Z3470,Z5307⟩,⟨⟨Z1179,Z7481,Z1179,Z1179⟩,Z2662,Z3823,Z5850⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u38 38),Z6426,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,(R u106 (R u102 Z1743 102) 106),(R u57 Z2914 57),Z4416⟩,⟨⟨(R u68 Z581 68),(R (R Z7006 u31 31) u47 47),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u57 Z2097 57),(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z5140 u103 103)⟩,⟨⟨(R u4 Z987 4),Z7276,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2347,Z3579,(R Z5537 u103 103)⟩,⟨⟨(R u57 Z1248 57),Z7673,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2713,Z3873,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6106 u74 74),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z7779 u31 31) u47 47),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,(R u117 Z2742 117),Z4161⟩,⟨⟨(R u4 Z347 4),Z6630,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u68 Z1848 68),(R u57 Z3000 57),Z4626⟩,⟨⟨(R u15 Z716 15),(R Z7105 u74 74),(R u15 Z716 15),(R u15 Z716 15)⟩,Z2204,(R u128 Z3311 128),Z5180⟩,⟨⟨(R u117 Z1056 117),Z7399,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2485,Z3694,(R Z5735 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6206,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1497 u94 94),(R Z7844 u110 110),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u117 Z2784 117),Z4220⟩,⟨⟨(R u65 Z424 65),Z6823,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u102 Z1957 102),Z3052,Z4668⟩,⟨⟨(R u65 Z851 65),(R Z7185 u47 47),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2240,Z3382,(R Z5261 u103 103)⟩,⟨⟨(R Z1127 u94 94),(R Z7455 u31 31),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2582,Z3756,Z5828⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6314 u31 31),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u128 (R u96 Z1651 96) 128),(R u117 Z2845 117),(R Z4364 u91 91)⟩,⟨⟨Z546,(R Z6962 u31 31),Z546,Z546⟩,Z2039,(R u121 (R u117 Z3149 117) 121),Z4717⟩,⟨⟨Z966,(R Z7239 u31 31),Z966,Z966⟩,Z2302,Z3489,(R (R Z5460 u91 91) u103 103)⟩,⟨⟨Z1198,Z7567,Z1198,Z1198⟩,Z2667,Z3830,Z5858⟩⟩,⟨⟨⟨(R u102 (R u78 Z269 78) 102),Z6466,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,(R u106 (R u102 Z1755 102) 106),(R u57 Z2921 57),(R Z4528 u103 103)⟩,⟨⟨(R u15 Z615 15),(R Z7024 u47 47),(R u15 Z615 15),(R u15 Z615 15)⟩,(R u121 (R u106 Z2112 106) 121),(R u128 Z3247 128),(R Z5144 u103 103)⟩,⟨⟨(R u68 Z1002 68),(R Z7284 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2439,Z3586,Z5561⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z7688 u31 31) u94 94),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2717,Z3877,Z5982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17130 ok17130)
