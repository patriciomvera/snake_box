import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35356 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 675618013457858574) (lf 90117)) (node (lf 55528894341157) (lf 1035922479140667420) (lf 7231952435987167510576) (lf 55528894341157)) (node (lf 14027399365) (lf 9297996781644673400884) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 1022435872064864268) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646737) (lf 102263507337244) (lf 7969714097152671875092) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 126451891093532) (lf 8560226106682844512324) (lf 90673421184014633310388236)) (node (lf 1080978823225868432) (lf 116554944118838) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 1130517866417356832) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 8926511150) (lf 6789194535126662774806) (lf 14027202705)) (node (lf 101716973625493) (lf 963857189729648670) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 981896874993238092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 138003205521468) (lf 3293443) (lf 3293443))) (node (node (lf 14564139161) (lf 131950455947342) (lf 7969849211738563002400) (lf 14564139161)) (node (lf 1564857) (lf 981883680853491758) (lf 1564857) (lf 1564857)) (node (lf 108203214782563847118798918) (lf 8855419056655101018196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326257) (lf 6051252709085342334988) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204359) (lf 3391851) (lf 7969714093854136991758) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 98964099989532) (lf 7305793455477668479024) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 7896161325630509187124) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1022435872199081998) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 9060728860) (lf 792714902304587796) (lf 1155085)) (node (lf 34637904994343) (lf 86866653462558) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972369429) (lf 126451891093558) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 1022413883576811558) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 102258474139653) (lf 120956345876502) (lf 46731190509587)) (node (lf 66524279136309) (lf 94566053429292) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853195) (lf 8855419052257054507084) (lf 14832853195) (lf 14832853195)) (node (lf 3211535) (lf 124809335308356) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477269) (lf 1035945571099918422) (lf 8560036937906308562980) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 954865381221548078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 8855419057754612645974) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 990882087370522636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3252619) (lf 7674638246268285353998) (lf 1220741)) (node (lf 7046766629) (lf 1080966172666970140) (lf 7674701319752812838968) (lf 7046766629)) (node (lf 121509793800333) (lf 8855473082258443518004) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 1022425976996937748) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 25840603766799) (lf 837764097616855084) (lf 1044916484390223892) (lf 25840603766799)) (node (lf 11879686313) (lf 837756396002263070) (lf 11879686313) (lf 11879686313)) (node (lf 121510330671253) (lf 981886979388588090) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577773782) (lf 1022421580829409328) (lf 16577773782) (lf 16577773782))) (node (node (lf 47832447049751) (lf 9060728886) (lf 6494001599448057430048) (lf 47832447049751)) (node (lf 11585104751532957909034) (lf 1135001672419295276) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 712735) (lf 116556286296142) (lf 712735) (lf 712735)) (node (lf 3375389) (lf 124809335472216) (lf 3375389) (lf 3375389))) (node (node (lf 2080563215) (lf 8456536071) (lf 1044925280483246116) (lf 2080563215)) (node (lf 918844288368394372) (lf 1080980466318344238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131957033582760) (lf 1135026961187274842) (lf 131957033582760) (lf 131957033582760)) (node (lf 3211591) (lf 7969822179145682452492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335889) (lf 3359103) (lf 7969930266636251168782) (lf 335889)) (node (lf 3154485291) (lf 8456355868) (lf 1044949469739221052) (lf 3154485291)) (node (lf 62127843434573) (lf 963882476215304246) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 138003474464790) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 3624255493) (lf 7010483406417541988374) (lf 5435957263)) (node (lf 12550824099) (lf 918821193858514974) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 963872583295090746) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 124809335210040) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 102263642112058) (lf 8560081971703559094304) (lf 5972893719)) (node (lf 1564735) (lf 8043735273822407524396) (lf 1564735) (lf 1564735)) (node (lf 5973352481) (lf 138546787418190) (lf 5973352481) (lf 5973352481)) (node (lf 3211559) (lf 6493920523659648335884) (lf 3211559) (lf 3211559))) (node (node (lf 10625473221738958618640) (lf 8456699911) (lf 7674674288259443916838) (lf 10625473221738958618640)) (node (lf 1035945575462789254) (lf 8456699950) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958125) (lf 124807724097604) (lf 1958125) (lf 1958125)) (node (lf 3490133) (lf 7969930265536739541004) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155655) (lf 3375461) (lf 7674521152677973508110) (lf 155655)) (node (lf 88255274414894044227608580) (lf 94566456066076) (lf 8560118009296671146032) (lf 88255274414894044227608580)) (node (lf 15638077641) (lf 8043699249423435006004) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 1022399588314824718) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793767374980) (lf 119855827861532) (lf 738671706776043540) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 138546787581980) (lf 8560262142076933308496) (lf 97318390292645)) (node (lf 5704933395) (lf 117655797940278) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 138003474546720) (lf 1859763) (lf 1859763))) (node (node (lf 3422724115) (lf 837768495663366196) (lf 7969786155846221561878) (lf 3422724115)) (node (lf 1098979476296319140) (lf 1035914782559731742) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103972048106303450790821912) (lf 7896161338824648720460) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178761) (lf 127550328954940) (lf 3178761) (lf 3178761))) (node (node (lf 12550660235) (lf 138547525812302) (lf 7674728328156437577760) (lf 12550660235)) (node (lf 1515697) (lf 112155286749230) (lf 1515697) (lf 1515697)) (node (lf 131407277777095) (lf 1035944469373681748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 720652910220017676) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3285391) (lf 738668408241160206) (lf 1335435)) (node (lf 92370185240710) (lf 112155286749212) (lf 8560181059691454447664) (lf 92370185240710)) (node (lf 12249124497688531386436) (lf 954862085505450036) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 1022399588717477908) (lf 8523735143) (lf 8523735143))) (node (node (lf 80999653353768227677749252) (lf 86870478929950) (lf 828743699323617300) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 86868129857566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544182333624451366932) (lf 131949851967542) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443416757) (lf 1022421580158320678) (lf 16443416757) (lf 16443416757))) (node (node (lf 83417800140907063963435012) (lf 9060335670) (lf 990896381692985366) (lf 83417800140907063963435012)) (node (lf 11511025036863824265240) (lf 7527082324569524437036) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053766861) (lf 112158239916108) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178773) (lf 1130517868967493702) (lf 3178773) (lf 3178773))) (node (node (lf 1279055281669775380) (lf 119853479051269) (lf 990888686051000356) (lf 1279055281669775380)) (node (lf 55530505183301) (lf 102263037575214) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 117656200708182) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277117) (lf 7969741114352389636108) (lf 3277117) (lf 3277117)))) (node (node (node (lf 122887) (lf 3449251) (lf 828740400788733966) (lf 122887)) (node (lf 11342766245) (lf 954875276826345500) (lf 7674728341350577111096) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 1080962875072053300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177961) (lf 124809334915092) (lf 16175177961) (lf 16175177961))) (node (node (lf 81605370651179753903570950) (lf 94566926106668) (lf 7305793440084505690132) (lf 81605370651179753903570950)) (node (lf 16174686353) (lf 963857187447685150) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 102262635085882) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164280) (lf 1022435874480783408) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84023517546408279848181766) (lf 954865384510095418) (lf 7674593220167616217120) (lf 84023517546408279848181766)) (node (lf 33539064504365) (lf 7896044227642150830124) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107619407) (lf 1035945568885194830) (lf 6107619407) (lf 6107619407)) (node (lf 3522845) (lf 5534662810227242549260) (lf 3522845) (lf 3522845))) (node (node (lf 10805829775) (lf 126452293746693) (lf 7969876235535350530084) (lf 10805829775)) (node (lf 1630279) (lf 117655797940270) (lf 1630279) (lf 1630279)) (node (lf 131957033337000) (lf 126452293746788) (lf 131957033337000) (lf 131957033337000)) (node (lf 3375437) (lf 936825693676208140) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598057) (lf 3473791) (lf 675621311992741908) (lf 598057)) (node (lf 11611234467) (lf 116556688949276) (lf 7969876249829001691198) (lf 11611234467)) (node (lf 5436448841) (lf 1135019264605519926) (lf 5436448841) (lf 5436448841)) (node (lf 811059) (lf 1022413883174158368) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 102263507337262) (lf 7969714098252183502870) (lf 3288604689)) (node (lf 31339638579221) (lf 1080950779504345118) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108004270019068102) (lf 981886981804605498) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347516) (lf 124807320944700) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 112159112495180) (lf 7969822190140798730272) (lf 3825475609)) (node (lf 34638576082975) (lf 963864886713696300) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 126452293746766) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 7231790286609372577804) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 138546921832455) (lf 936839987327369254) (lf 2617548835)) (node (lf 5973286983) (lf 954862082686631988) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 1022405085738827788) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 5903624714399380570126) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 6125039686479826386958) (lf 286731)) (node (lf 6641602578041397330052) (lf 98959670804508) (lf 936845484885508144) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 954862082686828596) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 1022413881966198798) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155211) (lf 9060515868) (lf 990882087907393556) (lf 1155211)) (node (lf 130304007577741) (lf 774706004037566494) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1035947767908483126) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 1022418281489170468) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 954862085975212084) (lf 7231952421693516349462) (lf 12013707411)) (node (lf 1098979476296204436) (lf 9298194927933650157598) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 977398781112287384) (lf 954875279242330188) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 1022435875420307518) (lf 3293449) (lf 3293449))) (node (node (lf 14698373259) (lf 981901273039798279) (lf 7674737335355692335136) (lf 14698373259)) (node (lf 1597507) (lf 119852807667758) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 8855473099850629562452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227961) (lf 7969714092754625363980) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597603) (lf 3457393) (lf 7305658328797149446158) (lf 1597603)) (node (lf 126455045701766) (lf 6711328796) (lf 1044956071641022512) (lf 126455045701766)) (node (lf 121510062301387) (lf 8486484157588052852788) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449731119) (lf 1022408384810631188) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743115) (lf 86869874556933) (lf 7969822183543728963604) (lf 95117487743115)) (node (lf 62125695688749) (lf 86869874688030) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237843) (lf 918836583800078394) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147495) (lf 1022435873809694758) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283283) (lf 131950321729590) (lf 1044956069896192022) (lf 117110136283283)) (node (lf 12416622761) (lf 8855247897879028072492) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 1080976069211586636) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293461) (lf 972891875365814352) (lf 3293461) (lf 3293461))) (node (node (lf 1302559) (lf 119855223881735) (lf 7231952429390097743908) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 117653516173358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1135024762298269782) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3219847) (lf 936826793187835918) (lf 1171591)) (node (lf 11879653541) (lf 112158239719452) (lf 882809985133166652) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 102259816349750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145137) (lf 1022408384944848918) (lf 16175145137) (lf 16175145137))) (node (node (lf 711647915559436422) (lf 94566926286892) (lf 990906277163565076) (lf 711647915559436422)) (node (lf 3959857203) (lf 86869472100382) (lf 3959857203) (lf 3959857203)) (node (lf 5973401671) (lf 8043735281518988918842) (lf 5973401671) (lf 5973401671)) (node (lf 1024123) (lf 101161714024504) (lf 1024123) (lf 1024123))) (node (node (lf 711652314142883974) (lf 102261292744711) (lf 6789194540624220913696) (lf 711652314142883974)) (node (lf 68723570860077) (lf 9297996777246626889772) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523571231) (lf 117656200593486) (lf 8523571231) (lf 8523571231)) (node (lf 3522851) (lf 6493893502061884063756) (lf 3522851) (lf 3522851))) (node (node (lf 12819095703) (lf 131949851967493) (lf 6789194543922755797030) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 1080983764853276718) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 1080990362862747750) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 7674701295563557027852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384583) (lf 86870478536732) (lf 6125039689778361270292) (lf 1384583)) (node (lf 12550758539) (lf 119853479051292) (lf 990906279982137406) (lf 12550758539)) (node (lf 101553901283135817486237712) (lf 119852807864374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056437) (lf 124805307662368) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 116557158711342) (lf 738672806287671318) (lf 10805715087)) (node (lf 33538661720085) (lf 8043735266125826129950) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 102263037919290) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523735103) (lf 108858295500860) (lf 8523735103) (lf 8523735103))) (node (node (lf 10805780631) (lf 112159246762060) (lf 882793492458733600) (lf 10805780631)) (node (lf 69823216672815) (lf 1035922480349102124) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 8456699982) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 8559955859918876213260) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 1080950779503951900) (lf 7674701309857208188966) (lf 11476967587)) (node (lf 7047028805) (lf 98964100005940) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 1022418279878557708) (lf 1958059) (lf 1958059)) (node (lf 3440987) (lf 7010429358823966933006) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 7010483402019495477262) (lf 77978150488493595035746308)) (node (lf 810742502202318980) (lf 981883680853491740) (lf 7674701315354766327856) (lf 810742502202318980)) (node (lf 14698520779) (lf 1080962874132250676) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 1022421578547707918) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 9060679708) (lf 7010510426915794632724) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 810734797835321374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 119855223881782) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 1022424878559035428) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 1080962875541815348) (lf 8560117995003019984918) (lf 14161207443)) (node (lf 34638441930775) (lf 1134993975972691998) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311240331416) (lf 963882478497087564) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244301) (lf 1022425980218163268) (lf 3244301) (lf 3244301))) (node (node (lf 119859250970762) (lf 116556286296071) (lf 8560226086891635212320) (lf 119859250970762)) (node (lf 13356277955) (lf 8053506094) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1080980467258097748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 738667308729532428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3391859) (lf 8560036925811680657422) (lf 172037)) (node (lf 3825541159) (lf 8456159260) (lf 972878680487854136) (lf 3825541159)) (node (lf 121510062301381) (lf 1035926877187637300) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 124804502355988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918813498284261508) (lf 94566925844524) (lf 882786895388966932) (lf 918813498284261508)) (node (lf 11216124826914795126824) (lf 8855247890182446678046) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134705007239381) (lf 9298077849736501100602) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523800631) (lf 1022418282294476848) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230218758660702340) (lf 138547525812278) (lf 738678303845810208) (lf 7822230218758660702340)) (node (lf 94905178124558541550665770) (lf 837764092583657516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1040475) (lf 963886874261880910) (lf 1040475) (lf 1040475)) (node (lf 3227927) (lf 138003474939984) (lf 3227927) (lf 3227927))) (node (node (lf 34636831121423) (lf 8926462052) (lf 855774093315112996) (lf 34636831121423)) (node (lf 117111478853827) (lf 138546787237934) (lf 117111478853827) (lf 117111478853827)) (node (lf 108807751456828358694338600) (lf 119855223963738) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 8560081960708442816524) (lf 3260741) (lf 3260741)))) (node (node (node (lf 57349) (lf 3441021) (lf 7305766415188206534670) (lf 57349)) (node (lf 15637815465) (lf 6711525404) (lf 972885277557686332) (lf 15637815465)) (node (lf 43435743043599) (lf 102262634922038) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 1022425977131155478) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 1135001673023848492) (lf 6125039690877872898070) (lf 1187857)) (node (lf 3691405347) (lf 837756400565698590) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 954865384040333370) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072827) (lf 1022425979412856888) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 102263642062906) (lf 7305703374689027883040) (lf 1253401)) (node (lf 68723570810909) (lf 94564711514156) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288354633530064926) (lf 1135026961187029070) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3260709) (lf 7969633027961332547596) (lf 3260709) (lf 3260709))) (node (node (lf 2214846493) (lf 138547391594616) (lf 990888686185218086) (lf 2214846493)) (node (lf 127008023044291) (lf 8456536110) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 1135039055949430896) (lf 811083) (lf 811083)) (node (lf 3375445) (lf 7969876222341210996748) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384581) (lf 98964972404764) (lf 7010483405318030360596) (lf 1384581)) (node (lf 26941055082509) (lf 131948912345116) (lf 7674737355146901635140) (lf 26941055082509)) (node (lf 114912656949392) (lf 138546787237942) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056439) (lf 1130511269347491872) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 8053440517) (lf 7231871356900223533078) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 9298113863140357341214) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426882133) (lf 102263038083130) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 124808529051708) (lf 3162371) (lf 3162371))) (node (node (lf 12416393365) (lf 126450682937349) (lf 120957016965152) (lf 12416393365)) (node (lf 12819325087) (lf 94566456688684) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 8855401042256591503444) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 7010438364923710062604) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 837764092583575580) (lf 7969930279830390702118) (lf 12013887651)) (node (lf 13490512069) (lf 7896044232040197341236) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 1022421578413490188) (lf 2056363) (lf 2056363)) (node (lf 3244383) (lf 5903633721598635327502) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 7010438366023221690382) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1080958476085461020) (lf 7674674293757002055728) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 837768495193604148) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 124809334849548) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384601) (lf 102263641554972) (lf 990879888884105236) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 126452293746716) (lf 8560262135479863541828) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 116556286296118) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 1022435873407041568) (lf 2056403) (lf 2056403))) (node (node (lf 7674638256168252850316) (lf 8456093703) (lf 792716001816215574) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 963857190132301854) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865689) (lf 1080976068271784012) (lf 66526426865689) (lf 66526426865689)) (node (lf 3416479) (lf 14764761148) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576596) (lf 8926462030) (lf 990896382364074016) (lf 7969822190145161576596)) (node (lf 1564849) (lf 1080962874132037678) (lf 1564849) (lf 1564849)) (node (lf 108203214782563847118798886) (lf 981901275053113428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 6125039685380314759180) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3457387) (lf 990879888481452046) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1135006070465789980) (lf 7674728336952530599984) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 8043735278220454035508) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 124809334865934) (lf 8523751535) (lf 8523751535))) (node (node (lf 42334217674763) (lf 86870478667806) (lf 7010555462912068419604) (lf 42334217674763)) (node (lf 26941189316623) (lf 954849988058660894) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 1135033558256894006) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1022418281623388198) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 102263507337270) (lf 7231979443291280621590) (lf 29139004497941)) (node (lf 66524279136297) (lf 94566456082476) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020867820241098) (lf 981896877409255500) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244303) (lf 138003474841668) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477261) (lf 117655797940229) (lf 6789194542823244169252) (lf 33537319477261)) (node (lf 1613893) (lf 102261292744750) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 981902374564741206) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 6494001588452941152268) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3375481) (lf 7969786151448175050766) (lf 1351813)) (node (lf 3825606697) (lf 1135009369000722460) (lf 7969849224932702535736) (lf 3825606697)) (node (lf 130305886822541) (lf 1035926878395613236) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194345) (lf 1022431474555158548) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789811215) (lf 837764097751072812) (lf 7674701299961603538964) (lf 43432789811215)) (node (lf 11879686289) (lf 918821190502891550) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 102261292908602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 1022424879364341808) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84022336846697872777953286) (lf 918836587491065914) (lf 6789149504627947126816) (lf 84022336846697872777953286)) (node (lf 12819325107) (lf 94566456148012) (lf 12819325107) (lf 12819325107)) (node (lf 1040463) (lf 116556688949326) (lf 1040463) (lf 1040463)) (node (lf 3391773) (lf 1044959922616074328) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 9060728932) (lf 7674701308757696561188) (lf 4228112407)) (node (lf 954873085387358340) (lf 116556286296110) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1080992019110232232) (lf 119855224127578) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260743) (lf 990893082486964236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 3383707) (lf 990906276760911886) (lf 598033)) (node (lf 3959791659) (lf 981901273039798300) (lf 120960775290940) (lf 3959791659)) (node (lf 5436465225) (lf 112156897542198) (lf 5436465225) (lf 5436465225)) (node (lf 974931) (lf 1044959918186889238) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 8925921326) (lf 7231844335302459260950) (lf 2214731789)) (node (lf 12550824083) (lf 963857187447881758) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 8855419042361449857082) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 138003474743352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 981896874993221639) (lf 828750296393383968) (lf 2214797333)) (node (lf 34638576148527) (lf 954857685714108460) (lf 34638576148527) (lf 34638576148527)) (node (lf 193519952724000) (lf 8456536142) (lf 193519952724000) (lf 193519952724000)) (node (lf 3227943) (lf 6789068428839538032652) (lf 3227943) (lf 3227943))) (node (node (lf 10805829785) (lf 9060728952) (lf 990893084231794726) (lf 10805829785)) (node (lf 1646665) (lf 138546921832494) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 1022395190134030348) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 990906276626694156) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3391845) (lf 7969669057857863204878) (lf 286727)) (node (lf 99517145063587) (lf 5234868252) (lf 855780690384879664) (lf 99517145063587)) (node (lf 15638143177) (lf 8855355988668131672116) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 1022405085873045518) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 6711115781) (lf 7010501419716539875348) (lf 1138699)) (node (lf 97318390292621) (lf 8456699932) (lf 1044956073788506192) (lf 97318390292621)) (node (lf 14430150867) (lf 1135024762163740726) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 1044959918857977888) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 918833288956182580) (lf 990888685111476246) (lf 5570207763)) (node (lf 1098979476296319124) (lf 1080950779504525342) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441764553) (lf 8043735291414593568844) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 127558583386172) (lf 3211529) (lf 3211529))) (node (node (lf 14698143883) (lf 8926511182) (lf 7969876233336327274528) (lf 14698143883)) (node (lf 1515681) (lf 5234933806) (lf 1515681) (lf 1515681)) (node (lf 135805324288199) (lf 1080980466318475348) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522869) (lf 7010483400919983849484) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3375473) (lf 6789149494732342476814) (lf 1597579)) (node (lf 1035920284480454790) (lf 5234933788) (lf 7969930285327948841008) (lf 1035920284480454790)) (node (lf 12248998395249496195084) (lf 8043744285419708792884) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927727) (lf 1022405086275698708) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 1035914784774340638) (lf 7010591491709087449108) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 1035914782559289374) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 138546787582006) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 138554908508340) (lf 1022424878693253158) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 83418980732527781374738436) (lf 116553870131205) (lf 7305793441184017317910) (lf 83418980732527781374738436)) (node (lf 94300641405253634983526424) (lf 810742496161595436) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103053717709) (lf 112158642569292) (lf 139103053717709) (lf 139103053717709)) (node (lf 3195157) (lf 1022435875957178438) (lf 3195157) (lf 3195157))) (node (node (lf 1279055281669775372) (lf 119853479051271) (lf 8560081973902582349860) (lf 1279055281669775372)) (node (lf 55531042054213) (lf 112155421147182) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500754985) (lf 1080981566769725526) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309885) (lf 990883186882166796) (lf 3309885) (lf 3309885)))) (node (node (node (lf 188423) (lf 3473785) (lf 7010591488410552565774) (lf 188423)) (node (lf 11879653543) (lf 112156897542172) (lf 7969930289725995352120) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 1135006070466347060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177937) (lf 1044959918052671508) (lf 16175177937) (lf 16175177937))) (node (node (lf 81605370723245044590043142) (lf 954857687928700972) (lf 7674728321559367811092) (lf 81605370723245044590043142)) (node (lf 1080961228892078224) (lf 981871586225602590) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9003002017000365523092) (lf 1135009369000886330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466033208) (lf 124809335144496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 118207768879251) (lf 981886982274367546) (lf 7969741125347505913888) (lf 118207768879251)) (node (lf 33539064504349) (lf 8043618180232095678508) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107619359) (lf 1080981565829988430) (lf 6107619359) (lf 6107619359)) (node (lf 3211553) (lf 5903597691702104670220) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 126452763705446) (lf 8560172045895129923620) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 117656200593454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 131949851967588) (lf 909421) (lf 909421)) (node (lf 3391821) (lf 972854491232043020) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 7010438369321756573716) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 981902372551442460) (lf 8560172060188781084734) (lf 12550774955)) (node (lf 7583965261) (lf 112158642372662) (lf 7583965261) (lf 7583965261)) (node (lf 679987) (lf 1130500274231050272) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 102258474074119) (lf 990879889018322966) (lf 5436088337)) (node (lf 33538930286629) (lf 86869472296990) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 1035930175722520634) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549853) (lf 107758783856700) (lf 16980549853) (lf 16980549853))) (node (node (lf 5972959257) (lf 112158642372613) (lf 990893083829141536) (lf 5972959257)) (node (lf 69823216705583) (lf 981879285223211052) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 131949449314382) (lf 811075) (lf 811075)) (node (lf 3391789) (lf 7674512144379207122956) (lf 3391789) (lf 3391789))) (node (node (lf 2885984291) (lf 138547525828732) (lf 972868784883204134) (lf 2885984291)) (node (lf 7047028807) (lf 963869282075590708) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 1022407284762116108) (lf 1958115) (lf 1958115)) (node (lf 3342681) (lf 6124985643284297842702) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 6493974567954688507918) (lf 548875)) (node (lf 774711505958748292) (lf 837768490630152220) (lf 972874282441343024) (lf 774711505958748292)) (node (lf 6107553867) (lf 963869282075787316) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 1022418280012775438) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 126452897726492) (lf 8560027921910960783380) (lf 11476770955)) (node (lf 130303739076749) (lf 774706005379743774) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 1080983764853276726) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 90166597746724) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 981883683739484212) (lf 7674674279463350894614) (lf 14161191059)) (node (lf 31339772796967) (lf 1035914784170360862) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311374647448) (lf 954875279644983372) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326217) (lf 124809335259198) (lf 3326217) (lf 3326217))) (node (node (lf 102265185779850) (lf 116557158842452) (lf 7969885240535582031904) (lf 102265185779850)) (node (lf 4765294659) (lf 6711328814) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1035944470581657684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 990879888347234316) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7674593210272011567118) (lf 7158066364012550996100)) (node (lf 1384489) (lf 126450682740764) (lf 855785088431390776) (lf 1384489)) (node (lf 114912724082829) (lf 8855419039062914973748) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194343) (lf 1022413882368851988) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552835723) (lf 86870345105438) (lf 990893083023835156) (lf 112711552835723)) (node (lf 62125695688745) (lf 810734797969588254) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307530389) (lf 7896125300132025040954) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 124809335062566) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136316053) (lf 131950455947318) (lf 6125057710773940551712) (lf 117110136316053)) (node (lf 12416622745) (lf 810742498980167724) (lf 12416622745) (lf 12416622745)) (node (lf 138553297895628) (lf 1135019264605880396) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326229) (lf 1022435876628267088) (lf 3326229) (lf 3326229))) (node (node (lf 18144022421519) (lf 126452763508836) (lf 7674674287159932289060) (lf 18144022421519)) (node (lf 97926681115941660810297348) (lf 119852807864366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 1035947767908565082) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178821) (lf 7674638245168773726220) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1237127) (lf 3375485) (lf 972855590743670798) (lf 1237127)) (node (lf 12416524453) (lf 112158642372636) (lf 936853181466918972) (lf 12416524453)) (node (lf 5436465223) (lf 954865381221548086) (lf 5436465223) (lf 5436465223)) (node (lf 132506789224625) (lf 82470016352278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 79174434898054) (lf 1080958477495304236) (lf 990910675210141716) (lf 79174434898054)) (node (lf 3557187619) (lf 1134993975837900830) (lf 3557187619) (lf 3557187619)) (node (lf 5973401623) (lf 954865382295502906) (lf 5973401623) (lf 5973401623)) (node (lf 1040507) (lf 124806918275128) (lf 1040507) (lf 1040507))) (node (node (lf 963853893275631750) (lf 102263641899066) (lf 792721499374354464) (lf 963853893275631750)) (node (lf 68723570860061) (lf 837764097147093036) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523538511) (lf 119853479051342) (lf 8523538511) (lf 8523538511)) (node (lf 3178789) (lf 639588116927201292) (lf 3178789) (lf 3178789))) (node (node (lf 12819095695) (lf 131950321844336) (lf 792724797909237798) (lf 12819095695)) (node (lf 118210990497987) (lf 1135026961187029038) (lf 118210990497987) (lf 118210990497987)) (node (lf 909411) (lf 126452293894246) (lf 909411) (lf 909411)) (node (lf 3244369) (lf 7969849200743446724620) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646727) (lf 94566925828124) (lf 6493974571253223391252) (lf 1646727)) (node (lf 837764100167843978) (lf 119854821228572) (lf 8560226103384309628990) (lf 837764100167843978)) (node (lf 132505178579145) (lf 6711525430) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 137999447195680) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 119855693643822) (lf 990882088041611286) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 954849989132714014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 1035930177333149754) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529086) (lf 124807857881148) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393367) (lf 117656804573262) (lf 891800691847692320) (lf 12416393367)) (node (lf 69823216672799) (lf 1035922480751755308) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859747) (lf 138546921832526) (lf 1859747) (lf 1859747)) (node (lf 3359023) (lf 5903633720499123699724) (lf 3359023) (lf 3359023))) (node (node (lf 12013838499) (lf 86869874556956) (lf 7969849215037097885734) (lf 12013838499)) (node (lf 5973352521) (lf 1135006070465806388) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 76972458213388) (lf 1859787) (lf 1859787)) (node (lf 3473755) (lf 7231790287708884205582) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 7231844330904412749838) (lf 1138821)) (node (lf 1368103) (lf 98962757812252) (lf 7969849220534656024624) (lf 1368103)) (node (lf 13758980235) (lf 98964100202548) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 1022424877082640398) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 138547391594524) (lf 7674593213570546450452) (lf 13624270987)) (node (lf 1062946280693907596) (lf 86865042849822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 126450683117622) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 1022435873675477028) (lf 8389566549) (lf 8389566549))) (node (node (lf 1466515) (lf 98964972961844) (lf 855766396733718550) (lf 1466515)) (node (lf 31339772698647) (lf 94561624244268) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 963882478899740748) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 1022431477776384068) (lf 3260685) (lf 3260685))) (node (node (lf 119859250872458) (lf 116557159055444) (lf 990910676015448096) (lf 119859250872458)) (node (lf 14161584323) (lf 138546787041326) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 116556689244244) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7231862344203410636812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 303109) (lf 3424627) (lf 6789194530728616263694) (lf 303109)) (node (lf 7046766631) (lf 918836583665713180) (lf 120958627577912) (lf 7046766631)) (node (lf 114912724033677) (lf 1080962874132430900) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 137998641889300) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7527046280383705464964) (lf 810742499852582956) (lf 936830091722719252) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 810734802398773278) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237781) (lf 918836587021303866) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 96763667513392) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087049461892) (lf 8456159237) (lf 7010501426313609642016) (lf 954862087049461892)) (node (lf 11585104751533025091634) (lf 918828887084285996) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 745503) (lf 981901273039798350) (lf 745503) (lf 745503)) (node (lf 3277079) (lf 1044959922079203408) (lf 3277079) (lf 3277079))) (node (node (lf 2214846479) (lf 138547391594596) (lf 936838887815741476) (lf 2214846479)) (node (lf 117111747289283) (lf 8456355886) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404873) (lf 9298194960918998990938) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293509) (lf 828739301277106188) (lf 3293509) (lf 3293509)))) (node (node (node (lf 139271) (lf 3473789) (lf 7674701296663068655630) (lf 139271)) (node (lf 15637881001) (lf 131948912164892) (lf 936857579513495612) (lf 15637881001)) (node (lf 5302181903) (lf 1135009369000722486) (lf 5302181903) (lf 5302181903)) (node (lf 958563) (lf 1130517865746268182) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 94566926499884) (lf 6493974572352735019030) (lf 1140973581)) (node (lf 12550840499) (lf 7896125284738862252062) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 8043744288718243676218) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056411) (lf 1022431476971077688) (lf 2056411) (lf 2056411))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 7674638256163890004000) (lf 1677910037)) (node (lf 68723570745373) (lf 94566053691436) (lf 68723570745373) (lf 68723570745373)) (node (lf 729169) (lf 119855223881806) (lf 729169) (lf 729169)) (node (lf 3309861) (lf 5903624713299868942348) (lf 3309861) (lf 3309861))) (node (node (lf 2214846481) (lf 138547525812344) (lf 8560081975002093977638) (lf 2214846481)) (node (lf 963880284776317062) (lf 126452293746734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811051) (lf 138546921832568) (lf 811051) (lf 811051)) (node (lf 3391829) (lf 990899679556829196) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646725) (lf 98959536390151) (lf 7231844334202947633172) (lf 1646725)) (node (lf 33538393350157) (lf 8053882908) (lf 990900782826569796) (lf 33538393350157)) (node (lf 1080978823225868432) (lf 8456355894) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 1022425977802244128) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 8926461998) (lf 7305658333195195957270) (lf 14026940557)) (node (lf 101716973740197) (lf 954849990877544478) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401673) (lf 1135009369135480890) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 138002668585020) (lf 3195139) (lf 3195139))) (node (node (lf 14563877013) (lf 131948912164869) (lf 1044923081459990560) (lf 14563877013)) (node (lf 12819316894) (lf 1135001672554086444) (lf 12819316894) (lf 12819316894)) (node (lf 107598678076771388835266596) (lf 963886876543598676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244337) (lf 7674521151578461880332) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 918828887084204060) (lf 990906278371524646) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 8043618184630142189620) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1022424876948422668) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 6124994650483552600078) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 7231799294908138962958) (lf 286725)) (node (lf 88255274378863047984037892) (lf 94566053412892) (lf 7969822198936891752496) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 918833285265195060) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 1044959917515800588) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646745) (lf 9060335644) (lf 8560009907512451268628) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 131949449314332) (lf 8560226107782356140102) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 116556688949302) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 1130522264463933472) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 9060728878) (lf 7010555464011580047382) (lf 1204243)) (node (lf 134702591025301) (lf 9298140884738121613342) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901705) (lf 112158239735884) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 15235514428) (lf 3514795) (lf 3514795))) (node (node (lf 12550660243) (lf 9060679758) (lf 8560145022098342395936) (lf 12550660243)) (node (lf 1564833) (lf 98964502642734) (lf 1564833) (lf 1564833)) (node (lf 108203214782563297027211302) (lf 9298140914424935563348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 6493974566855176880140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3506539) (lf 8560009904213916385294) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 98964502642716) (lf 990899681972748336) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 954862083760619572) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 138003474399246) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 86870344515614) (lf 7674638249566820237332) (lf 24740957921293)) (node (lf 34637904994319) (lf 963857187447619614) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972254741) (lf 126452293746742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549845) (lf 91266109374502) (lf 16980549845) (lf 16980549845))) (node (node (lf 46731190542357) (lf 102263641554998) (lf 7674701301061115166742) (lf 46731190542357)) (node (lf 66524279136281) (lf 810742494550982700) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455565) (lf 1035940071327170636) (lf 121510733455565) (lf 121510733455565)) (node (lf 3260687) (lf 1044959921273897028) (lf 3260687) (lf 3260687))) (node (node (lf 33537050976269) (lf 117656804851798) (lf 792723698397610020) (lf 33537050976269)) (node (lf 55530505150531) (lf 102262634922030) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642343) (lf 981902374967394390) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195197) (lf 747674507984289804) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1613957) (lf 3408249) (lf 990888684574605326) (lf 1613957)) (node (lf 7046832169) (lf 102263037575196) (lf 990896383974686776) (lf 7046832169)) (node (lf 130306960629901) (lf 1035926878798266420) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194321) (lf 1130517865612050452) (lf 16175194321) (lf 16175194321))) (node (node (lf 43433863667727) (lf 918828890909671468) (lf 990896381558767636) (lf 43433863667727)) (node (lf 16174686381) (lf 86866653528094) (lf 16174686381) (lf 16174686381)) (node (lf 8117540287063797563540) (lf 1035930175722340410) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66527500640313) (lf 1022431476434206768) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84023517438318590189256710) (lf 102263507501114) (lf 747685503100567584) (lf 84023517438318590189256710)) (node (lf 12819325099) (lf 7527109346167288709164) (lf 12819325099) (lf 12819325099)) (node (lf 647199) (lf 981902372551442510) (lf 647199) (lf 647199)) (node (lf 3440925) (lf 127558584336488) (lf 3440925) (lf 3440925))) (node (node (lf 4228112399) (lf 1080990361923141637) (lf 7969849213937586257956) (lf 4228112399)) (node (lf 954875284410613892) (lf 116556688949294) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108541313192) (lf 1135026961321525338) (lf 128108541313192) (lf 128108541313192)) (node (lf 3293511) (lf 855760899175579660) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335897) (lf 3408255) (lf 5903633724897170210836) (lf 335897)) (node (lf 3959808043) (lf 116554944118812) (lf 127558113624124) (lf 3959808043)) (node (lf 7583965263) (lf 1035940071326974006) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 1022407286104293408) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 3624255495) (lf 7305631311597431685142) (lf 3288473613)) (node (lf 837768498751226002) (lf 981871586225799198) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 118211661586583) (lf 981886981401952314) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756220) (lf 1044959920468590648) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825410069) (lf 112159112331340) (lf 7231952427191074488352) (lf 3825410069)) (node (lf 34638576148511) (lf 954857687458938924) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859683) (lf 1080990361923141710) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 666609714691473420) (lf 3260711) (lf 3260711))) (node (node (lf 10805829777) (lf 138546921832453) (lf 8560118003799113007142) (lf 10805829777)) (node (lf 4899528773) (lf 837768490630168628) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 1022398488668962828) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 1044956069225103372) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3424613) (lf 990874390923231246) (lf 548871)) (node (lf 99517413499043) (lf 131948911902748) (lf 882802288551755824) (lf 99517413499043)) (node (lf 1663051) (lf 918833288083767348) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1022407284896333838) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 8926298140) (lf 7231862348601457147924) (lf 1006739467)) (node (lf 95119232770189) (lf 138546921832476) (lf 1044956074325377112) (lf 95119232770189)) (node (lf 14698586323) (lf 117656200593462) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 1022408385884373028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 98964972617780) (lf 828744798835245078) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 86869472477214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764505) (lf 954875277900152908) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 1022424880303865918) (lf 3227913) (lf 3227913))) (node (node (lf 14698373279) (lf 9060728910) (lf 990899680899006496) (lf 14698373279)) (node (lf 1450145) (lf 116553870131246) (lf 1450145) (lf 1450145)) (node (lf 135805324288167) (lf 116556286427220) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178809) (lf 7231844329804901122060) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3408241) (lf 747675607495917582) (lf 1335443)) (node (lf 1035920284480454790) (lf 117653515976732) (lf 990906279042613296) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 963869284760207412) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 1130491477332590612) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017446539126980612) (lf 86870479274014) (lf 7231952420594004721684) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 86869472034846) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308434414017740820) (lf 8456699958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 1022425978204897318) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 119852807667717) (lf 990906277297782806) (lf 83418980840614172431630340)) (node (lf 11511308765289750265880) (lf 7822230229749414133804) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510666338508) (lf 1035940072535146572) (lf 121510666338508) (lf 121510666338508)) (node (lf 3227925) (lf 124809335324742) (lf 3227925) (lf 3227925))) (node (node (lf 1279055281468375052) (lf 119855693889626) (lf 828752495416639524) (lf 1279055281468375052)) (node (lf 55531042086981) (lf 112158239719470) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 1135024762164019286) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162431) (lf 6789194529629104635916) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3506553) (lf 990893082621181966) (lf 319495)) (node (lf 12416524455) (lf 1035940071326973980) (lf 990906279579484216) (lf 12416524455)) (node (lf 8707854109071898132620) (lf 98964503199796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177905) (lf 1022405086409916438) (lf 16175177905) (lf 16175177905))) (node (node (lf 81605370723245044522893318) (lf 981879285692973100) (lf 7674737328758622568468) (lf 81605370723245044522893318)) (node (lf 1466419) (lf 86868129923102) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 102263037739066) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13872496543862660726840) (lf 138003474677808) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 118208171548823) (lf 102261292744709) (lf 990883188224344096) (lf 118208171548823)) (node (lf 68723570860085) (lf 8855274919476792344620) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523571279) (lf 117655797940302) (lf 8523571279) (lf 8523571279)) (node (lf 3244321) (lf 6051171644292049518604) (lf 3244321) (lf 3244321))) (node (node (lf 88521357582479) (lf 126452293746695) (lf 990906278237306916) (lf 88521357582479)) (node (lf 98531217785703672605851654) (lf 119853479051310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 8456700004) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 120955674787852) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1187975) (lf 3539327) (lf 990874391325884436) (lf 1187975)) (node (lf 11611234443) (lf 117655797940252) (lf 7674737351848366751806) (lf 11611234443)) (node (lf 5436448785) (lf 116553870327862) (lf 5436448785) (lf 5436448785)) (node (lf 111830139851395718072385586) (lf 1022418281220735008) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 112159112134702) (lf 8560009908611962896406) (lf 5436219409)) (node (lf 33538930286613) (lf 1134993975838097438) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068054) (lf 1080966172667314234) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980484317) (lf 124807723647036) (lf 16980484317) (lf 16980484317))) (node (node (lf 5973155865) (lf 112159112544332) (lf 8560118000500578123808) (lf 5973155865)) (node (lf 69823216705567) (lf 94566456524844) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 131949851967566) (lf 811043) (lf 811043)) (node (lf 3457325) (lf 7969660049559096819724) (lf 3457325) (lf 3457325))) (node (node (lf 87650737709102135901454371) (lf 86865042718748) (lf 120957419618342) (lf 87650737709102135901454371)) (node (lf 5436416069) (lf 981883680853508148) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 1022408384273760268) (lf 2056431) (lf 2056431)) (node (lf 3359067) (lf 6493920524759159963662) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 6789122473134578204686) (lf 286739)) (node (lf 810740302977712260) (lf 918833285130780700) (lf 120958090706992) (lf 810740302977712260)) (node (lf 5302214667) (lf 981883680853704756) (lf 5302214667) (lf 5302214667)) (node (lf 16175177933) (lf 78071969841166) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624254603) (lf 131950321729564) (lf 6494001592850987663380) (lf 13624254603)) (node (lf 792728653582860428) (lf 9297933719155262193694) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 119854821228598) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 124805576097828) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237139) (lf 98964972798004) (lf 7969822184643240591382) (lf 1237139)) (node (lf 31339772796951) (lf 1080950780444147742) (lf 31339772796951) (lf 31339772796951)) (node (lf 977398781112287384) (lf 8043744298613848326220) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178765) (lf 138003474792510) (lf 3178765) (lf 3178765))) (node (node (lf 119857371824266) (lf 116557293060180) (lf 7969930276531855818784) (lf 119857371824266)) (node (lf 5033730115) (lf 126450682740782) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1035944470984310868) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 8560009903114404757516) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3539313) (lf 7969741115451901263886) (lf 1089541)) (node (lf 2751782949) (lf 131948911968284) (lf 882806686598266936) (lf 2751782949)) (node (lf 112713566560397) (lf 981883682867068980) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108085478) (lf 1022418280415428628) (lf 16108085478) (lf 16108085478))) (node (node (lf 112711552868493) (lf 86869874556935) (lf 8560117993903508357140) (lf 112711552868493)) (node (lf 62125695688721) (lf 810734799580200990) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330785941) (lf 8855355991966666555450) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 138003474595878) (lf 8121147447) (lf 8121147447))) (node (node (lf 810731505810817156) (lf 8926462006) (lf 6493992592248802672672) (lf 810731505810817156)) (node (lf 101716906541208) (lf 9297969755648862617644) (lf 101716906541208) (lf 101716906541208)) (node (lf 745559) (lf 112158642733132) (lf 745559) (lf 745559)) (node (lf 3162391) (lf 1130522267685158992) (lf 3162391) (lf 3162391))) (node (node (lf 34636831121431) (lf 126452897726564) (lf 990893084097576996) (lf 34636831121431)) (node (lf 97926681115943860034904068) (lf 6711525422) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642313) (lf 1080983764853358682) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 7969786150348663422988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3391869) (lf 120955809005582) (lf 1368199)) (node (lf 15637749925) (lf 117653516173340) (lf 120959030247484) (lf 15637749925)) (node (lf 44535523106831) (lf 963872580610506806) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174948529) (lf 124804636573718) (lf 16174948529) (lf 16174948529))) (node (node (lf 86871083442310) (lf 1080958477629521964) (lf 1044956069761974292) (lf 86871083442310)) (node (lf 3557187603) (lf 86869874753566) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 8855392020763685584954) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 882806688678707256) (lf 1007707) (lf 1007707))) (node (node (lf 963857191877664902) (lf 1080966174076698682) (lf 7010555469509138186272) (lf 963857191877664902)) (node (lf 33538661785629) (lf 918828890037256236) (lf 33538661785629) (lf 33538661785629)) (node (lf 5839118367) (lf 1080983764853276750) (lf 5839118367) (lf 5839118367)) (node (lf 3195173) (lf 7010402336126691033100) (lf 3195173) (lf 3195173))) (node (node (lf 855771900802154638) (lf 131949851967495) (lf 7010555472807673069606) (lf 855771900802154638)) (node (lf 127007083520195) (lf 119855223881774) (lf 127007083520195) (lf 127007083520195)) (node (lf 909387) (lf 1135033558391292006) (lf 909387) (lf 909387)) (node (lf 3260753) (lf 990896381021896716) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187973) (lf 8925855772) (lf 6789122476433113088020) (lf 1187973)) (node (lf 1417261) (lf 119855223881756) (lf 990910678028714046) (lf 1417261)) (node (lf 132505178579089) (lf 131948912164918) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 1022421579755667488) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 8926298158) (lf 6494001593950499291158) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 8855392005370522796062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1080966173606936634) (lf 1777753) (lf 1777753)) (node (lf 2072817) (lf 138001997414460) (lf 2072817) (lf 2072817))) (node (node (lf 14563877015) (lf 119855693643854) (lf 936836688792485920) (lf 14563877015)) (node (lf 69823216607263) (lf 1080958477025542188) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 963886875201421396) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 6124994649384040972300) (lf 3457327) (lf 3457327))) (node (node (lf 11476983971) (lf 810742494416699420) (lf 990896382766727206) (lf 11476983971)) (node (lf 7047094345) (lf 98964502659124) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 124803965485068) (lf 1859755) (lf 1859755)) (node (lf 3490139) (lf 7674512145478718750734) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 7305631307199385174030) (lf 1204357)) (node (lf 56628540153895) (lf 1035926877187244060) (lf 990896383437815856) (lf 56628540153895)) (node (lf 14698504387) (lf 1135006070466002996) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 1022425976594284558) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 138547525812252) (lf 990883187419037716) (lf 1400971)) (node (lf 1062944631225090188) (lf 837756396002197534) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 8053882934) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 124809335046180) (lf 8389566517) (lf 8389566517))) (node (node (lf 1728659) (lf 1135006071070359604) (lf 936831191234347030) (lf 1728659)) (node (lf 34638307581975) (lf 837764092583591980) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558312547387064394) (lf 981896875664425036) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293453) (lf 1130517868833275972) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952547978) (lf 116557293273172) (lf 1044956070567280672) (lf 981886983952547978)) (node (lf 13624729795) (lf 8456159278) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 1135023662786642004) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 7674584201973245181964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 565253) (lf 3506547) (lf 792711603769704462) (lf 565253)) (node (lf 3288670245) (lf 102259816349724) (lf 1044936275599523896) (lf 3288670245)) (node (lf 121510062301325) (lf 98964100382772) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992432) (lf 1022424877485293588) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918828891447050372) (lf 810742494416699399) (lf 972858889278554132) (lf 918828891447050372)) (node (lf 11216124826914795094032) (lf 9297969747952281223198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704738771141) (lf 954865381221711930) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 124806381404208) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087250813060) (lf 8926511158) (lf 7231862355198526914592) (lf 954862087250813060)) (node (lf 11585104751533025091626) (lf 94563234922540) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 712783) (lf 116554944118862) (lf 712783) (lf 712783)) (node (lf 3293463) (lf 1130531063778312272) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 8456536069) (lf 972867685371576356) (lf 4228128799)) (node (lf 117111747322053) (lf 981901273039798318) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404841) (lf 1035947769519194202) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 7231952416195958210572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204807) (lf 3506557) (lf 7969849201842958352398) (lf 204807)) (node (lf 8560118009301034123428) (lf 8053702684) (lf 972891874627551292) (lf 8560118009301034123428)) (node (lf 1712209) (lf 102263037575222) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 1022435872735952918) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 94567060717612) (lf 6789122477532624715798) (lf 2214731791)) (node (lf 12148170915) (lf 918821192113684510) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 963872582892437562) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 1130517868027969592) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 1135009369739460666) (lf 7969786161343779700768) (lf 2214797335)) (node (lf 11658617006051033448476) (lf 1135001672419491884) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 729121) (lf 131948912345166) (lf 729121) (lf 729121)) (node (lf 3326245) (lf 6051198665889813790732) (lf 3326245) (lf 3326245))) (node (node (lf 2214830105) (lf 8456699909) (lf 828753594928267302) (lf 2214830105)) (node (lf 1035937878814244998) (lf 131949851967534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 614443) (lf 124805308178464) (lf 614443) (lf 614443)) (node (lf 3424597) (lf 8560172032700990390284) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253521) (lf 98965106622492) (lf 7305631310497920057364) (lf 1253521)) (node (lf 33538124849165) (lf 8456536092) (lf 8560181070686570725444) (lf 33538124849165)) (node (lf 131955422757008) (lf 963886874261880886) (lf 131955422757008) (lf 131955422757008)) (node (lf 2023635) (lf 1130512368859136032) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 138547391594542) (lf 7674593214670058078230) (lf 11879587985)) (node (lf 101716973740181) (lf 8043744273325080887326) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 954875276826361932) (lf 8120901719) (lf 8120901719)) (node (lf 3227907) (lf 118753900298300) (lf 3227907) (lf 3227907))) (node (node (lf 12416458905) (lf 131950321729614) (lf 7231979448788838760480) (lf 12416458905)) (node (lf 12819308721) (lf 98959670804526) (lf 12819308721) (lf 12819308721)) (node (lf 1892455) (lf 963886876946251860) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 7969669056758351577100) (lf 3260721) (lf 3260721))) (node (node (lf 1351717) (lf 94563234840604) (lf 828759092486406192) (lf 1351717)) (node (lf 14564270279) (lf 8855274923874838855732) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 1022425976460066828) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375457) (lf 6493929531958414721038) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 7305586271203111387150) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1135001672419213340) (lf 990893084902883376) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 7822338320538517733428) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 1022398488803180558) (lf 7584194605) (lf 7584194605))) (node (node (lf 1646761) (lf 117656804573212) (lf 6493992585651732906004) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 131949851967516) (lf 990910679236673616) (lf 90673421238059478307602444)) (node (lf 5704933443) (lf 981902372551442486) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 124809335013408) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 98964972421172) (lf 7674638250666331865110) (lf 1543675923)) (node (lf 828761849185206420) (lf 981871588641816606) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120901657) (lf 112158642389068) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 16846127164) (lf 3383707) (lf 3383707))) (node (node (lf 14698143891) (lf 138547391594574) (lf 7305793446681575456800) (lf 14698143891)) (node (lf 12416589985) (lf 102258474139694) (lf 12416589985) (lf 12416589985)) (node (lf 135805726957799) (lf 981901275455766612) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424565) (lf 6789122472035066576908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3539307) (lf 6493992582353198022670) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 102258474139676) (lf 8560172052492199690288) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8855392017465150701620) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 1044959917650018318) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217805837) (lf 86870478733342) (lf 990888684977258516) (lf 42334217805837)) (node (lf 34637770711055) (lf 981871586225537054) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623812) (lf 131949449314358) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 124805710315558) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801187861) (lf 8926117942) (lf 7969849206241004863510) (lf 46732801187861)) (node (lf 66524279119897) (lf 6862999537914772619308) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766869) (lf 1080976068271964236) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293455) (lf 1022431477910601798) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 117656804900950) (lf 7969786163542802956324) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 1135009369000722478) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 117655798054998) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244349) (lf 7010510422517748121612) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1105927) (lf 3424633) (lf 8560081961807954444302) (lf 1105927)) (node (lf 7046897705) (lf 112155421147164) (lf 8560145035292481929272) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 1080962874669400116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194289) (lf 1022435872601735188) (lf 16175194289) (lf 16175194289))) (node (node (lf 81604190059559036492267526) (lf 918828891043889196) (lf 8560145015501272629268) (lf 81604190059559036492267526)) (node (lf 16174686377) (lf 954849988058726430) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406036) (lf 1080966172667134010) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 1130517867491098672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517546404981246148614) (lf 102263641718842) (lf 7231871362397781671968) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 837764093925867564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1040415) (lf 117654455763022) (lf 1040415) (lf 1040415)) (node (lf 3490077) (lf 5460875833932270125068) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 126452763656294) (lf 7674728330355460833316) (lf 10805829783)) (node (lf 954875284611965060) (lf 981902372551442478) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1080992019110232232) (lf 126451891093604) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342663) (lf 882782497342455820) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598041) (lf 3441023) (lf 6789077440436839301140) (lf 598041)) (node (lf 3959775243) (lf 1080980466318344220) (lf 7674728344649111994430) (lf 3959775243)) (node (lf 5436465169) (lf 112158239719478) (lf 5436465169) (lf 5436465169)) (node (lf 811091) (lf 1022408385615937568) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 9060139054) (lf 7674566193072293806102) (lf 5435957261)) (node (lf 1482805) (lf 86868130119710) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9298140900131284402234) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065690684) (lf 104460248924220) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972893717) (lf 1080976069681348684) (lf 7674674284960909033504) (lf 5972893717)) (node (lf 69823216705591) (lf 8043744281021662281772) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 126451891093582) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863))) (node (node (lf 88521290481808) (lf 138547391611004) (lf 855775192826740774) (lf 88521290481808)) (node (lf 5436416071) (lf 98961281433652) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 1022399588180606988) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 5534689832924518449166) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 8559964868217642598414) (lf 155659)) (node (lf 99517413531813) (lf 8456093724) (lf 891809487940714544) (lf 99517413531813)) (node (lf 5302231115) (lf 918833288486420532) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 1022408384407977998) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 6711115783) (lf 7674584206371291693076) (lf 9597722763)) (node (lf 97318390243469) (lf 6641602572536254922782) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 119853479051318) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 1022413883442593828) (lf 2007157) (lf 2007157))) (node (node (lf 1220755) (lf 98965106835508) (lf 7010591492808599076886) (lf 1220755)) (node (lf 1098977826827436180) (lf 86869875130398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311374647496) (lf 8486457149184428113996) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260681) (lf 1130517868430622782) (lf 3260681) (lf 3260681))) (node (node (lf 14698373267) (lf 981901273039798277) (lf 8560172043696106668064) (lf 14698373267)) (node (lf 104465954111648) (lf 117653515976750) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108608413863) (lf 116556689080404) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211577) (lf 7674566187574735667212) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3441009) (lf 7231871352502177021966) (lf 1597587)) (node (lf 126455112851590) (lf 119852807667740) (lf 8560226095687728234544) (lf 126455112851590)) (node (lf 12249124497688531337228) (lf 981883681524891700) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735087) (lf 1022407285298987028) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017453136398098436) (lf 1134993976576671774) (lf 7674674278363839266836) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 1134993975837835294) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 138546921832502) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523817079) (lf 1130517866820010022) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840616371656237060) (lf 8926298166) (lf 990910675344359446) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 8043591158634331406380) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553297944788) (lf 1035940072937799756) (lf 138553297944788) (lf 138553297944788)) (node (lf 3277077) (lf 1044959921408114758) (lf 3277077) (lf 3277077))) (node (node (lf 10478020867438799912972) (lf 119855223881733) (lf 7010591500505180471332) (lf 10478020867438799912972)) (node (lf 97926090784102505085681668) (lf 112158642372654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 117656200872022) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 792710504258076684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3187075) (lf 855761998687207438) (lf 581639)) (node (lf 15637749927) (lf 1080976068271767580) (lf 1044956072177893432) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 1135006070600597556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145169) (lf 1130491477466808342) (lf 16175145169) (lf 16175145169))) (node (node (lf 711647915559436422) (lf 981879285827190828) (lf 7969930269934786052116) (lf 711647915559436422)) (node (lf 3691421747) (lf 1035914782559354910) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7896161328929044070458) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 1044959919931719728) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 118208171532435) (lf 102263507681338) (lf 8560036935707285307424) (lf 118208171532435)) (node (lf 33539064438813) (lf 837764096744439852) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107553823) (lf 1135024762163740750) (lf 6107553823) (lf 6107553823)) (node (lf 3277089) (lf 6124958620587021942796) (lf 3277089) (lf 3277089))) (node (node (lf 10671546511) (lf 126452897923174) (lf 1044956070835716132) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 1035947767908483118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 138546921832548) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 1044912086343712780) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253511) (lf 8925855751) (lf 6051252713483388846100) (lf 1253511)) (node (lf 12550758563) (lf 117656200593436) (lf 7969930293024530235454) (lf 12550758563)) (node (lf 7583965257) (lf 117653516173366) (lf 7583965257) (lf 7583965257)) (node (lf 2023669) (lf 87967574491168) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 8926117934) (lf 6789140491931134230550) (lf 9731956877)) (node (lf 31339638464533) (lf 86869874950174) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 102262635266106) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054703836) (lf 138001863180348) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10268893333) (lf 112158642372615) (lf 855771894291857440) (lf 10268893333)) (node (lf 34638307647519) (lf 8855473077860397006892) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892579) (lf 138546787582030) (lf 1892579) (lf 1892579)) (node (lf 3506477) (lf 990873291277369356) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 86866653331484) (lf 1044926379994873894) (lf 11208532131)) (node (lf 5973286981) (lf 1080962874132054068) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 1022413881831981068) (lf 1958091) (lf 1958091)) (node (lf 3391835) (lf 666610814203101198) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 720654009731645454) (lf 548899)) (node (lf 810742502000967812) (lf 98961281417244) (lf 1044931877553012784) (lf 810742502000967812)) (node (lf 13758980291) (lf 98962758025268) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 124804099702798) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171595) (lf 8926461980) (lf 747678906030800916) (lf 1171595)) (node (lf 1062946280693907620) (lf 774706005782396958) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 1135026961187029046) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1022421580024102948) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013723795) (lf 98962757812231) (lf 990893083158052886) (lf 12013723795)) (node (lf 34638441930791) (lf 86869875294238) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311374549144) (lf 8855401037858544992332) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 1044959920871243838) (lf 3195149) (lf 3195149))) (node (node (lf 119859250970770) (lf 116557159006292) (lf 990906277968871456) (lf 119859250970770)) (node (lf 5570601027) (lf 131948911968302) (lf 5570601027) (lf 5570601027)) (node (lf 9076843046387410583718) (lf 1080980466855444564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326265) (lf 6789140486433576091660) (lf 3326265) (lf 3326265)))) (node (node (node (lf 106501) (lf 3359091) (lf 990883187016384526) (lf 106501)) (node (lf 3288670247) (lf 138546787041308) (lf 936849882932019256) (lf 3288670247)) (node (lf 121509793849485) (lf 981883683269722164) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 81370504724500) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 86870479323166) (lf 855765297222090772) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 7822230222052832739358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 918836586618650682) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800679) (lf 1044959919260631078) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 138547391594550) (lf 6789140497428692369440) (lf 954846693886673028)) (node (lf 1531963) (lf 810742499382820908) (lf 1531963) (lf 1531963)) (node (lf 745551) (lf 1135019264740130892) (lf 745551) (lf 745551)) (node (lf 3211543) (lf 124809335406672) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 131950321729636) (lf 8560118002699601379364) (lf 2214846487)) (node (lf 112713432342723) (lf 8053702702) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642281) (lf 119854821310554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 990888684440387596) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 3416479) (lf 7231979438893234110478) (lf 1630343)) (node (lf 12416589993) (lf 119852807864348) (lf 1044939574134423612) (lf 12416589993)) (node (lf 5436465167) (lf 102261292744758) (lf 5436465167) (lf 5436465167)) (node (lf 8892402629997261095088) (lf 1022424877619511318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 86871016292486) (lf 94566926450732) (lf 6051252714582900473878) (lf 86871016292486)) (node (lf 3959873587) (lf 837756397344473118) (lf 3959873587) (lf 3959873587)) (node (lf 5839052823) (lf 954865383637680186) (lf 5839052823) (lf 5839052823)) (node (lf 1007675) (lf 1022424879901212728) (lf 1007675) (lf 1007675))) (node (node (lf 963857191810515078) (lf 102263507845178) (lf 7231916398394055458848) (lf 963857191810515078)) (node (lf 68723570810925) (lf 918828890439909420) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523472927) (lf 119854821228622) (lf 8523472927) (lf 8523472927)) (node (lf 3227941) (lf 7674485122781442850828) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 131950456062064) (lf 7969786164642314584102) (lf 1318945)) (node (lf 127008023060679) (lf 8053882926) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 131949852033136) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 8560145011103226118156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253509) (lf 9060073500) (lf 720657308266528788) (lf 1253509)) (node (lf 33538393350181) (lf 126450683117596) (lf 8560262132181328658494) (lf 33538393350181)) (node (lf 131955422757064) (lf 8053702710) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007219) (lf 1022424878290599968) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 131950321729582) (lf 747680005542428694) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 954849990474891294) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401685) (lf 1135009369001230394) (lf 5973401685) (lf 5973401685)) (node (lf 2064624) (lf 114355853721660) (lf 2064624) (lf 2064624))) (node (node (lf 10805780629) (lf 8926298190) (lf 972865486348320800) (lf 10805780629)) (node (lf 11732412989545260630046) (lf 1135001672419835948) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 107598678076773038304280644) (lf 8486466160781729382484) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178801) (lf 675616913946230796) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 94561624227868) (lf 8560172046994641551398) (lf 12013854883)) (node (lf 7047159881) (lf 837768491972378676) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 137998105018380) (lf 2056395) (lf 2056395)) (node (lf 3539291) (lf 990873291411587086) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 7674566188674247294990) (lf 1138823)) (node (lf 56628540203047) (lf 1080962874132037660) (lf 8560145030894435418160) (lf 56628540203047)) (node (lf 14698504331) (lf 98964502855732) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1022431474152505358) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 8455946247) (lf 6789194534027151147028) (lf 1663115)) (node (lf 1062946280693858444) (lf 918821190502826014) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369477) (lf 8456536118) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 1044959919126413348) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 98964973010996) (lf 972859988790181910) (lf 1220629)) (node (lf 1515577) (lf 981879282806931500) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 8486484170782192386124) (lf 14832853203) (lf 14832853203)) (node (lf 3162383) (lf 1022435875822960708) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 117656804687958) (lf 747687702123823140) (lf 18143888187405)) (node (lf 14161600707) (lf 102259816349742) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 981902373222563926) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 7969732107153134878732) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155205) (lf 3539315) (lf 7010555459613533536270) (lf 1155205)) (node (lf 3825541157) (lf 963872580610506780) (lf 7231979461982978293816) (lf 3825541157)) (node (lf 130306155323533) (lf 98964503035956) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 1130511268542185492) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918828891648401540) (lf 94566925910060) (lf 120956211658772) (lf 918828891648401540)) (node (lf 11216124826914660876304) (lf 810734802801426462) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311307415701) (lf 963872580610670650) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 138000520937520) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 8456159239) (lf 990882088712699936) (lf 1237015)) (node (lf 11585104750433446281258) (lf 94564711317548) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1040471) (lf 1080980466318344270) (lf 1040471) (lf 1040471)) (node (lf 3326231) (lf 120960775381080) (lf 3326231) (lf 3326231))) (node (node (lf 34636696838159) (lf 8926511204) (lf 120957285400612) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 116554944118830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957033582792) (lf 1080983765792981082) (lf 131957033582792) (lf 131957033582792)) (node (lf 3162439) (lf 7674674273965792755724) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204817) (lf 3539325) (lf 990896381156114446) (lf 204817)) (node (lf 1400875) (lf 138546787237916) (lf 120960238354492) (lf 1400875)) (node (lf 5436465229) (lf 112155421147190) (lf 5436465229) (lf 5436465229)) (node (lf 958515) (lf 124809334931478) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 98964972404782) (lf 720658407778156566) (lf 3288473615)) (node (lf 12148170899) (lf 918821193455861790) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 9298122885732774887482) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1022435875017654328) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 102263507894330) (lf 990888685782564896) (lf 3825410071)) (node (lf 11658900734476825231388) (lf 94566456344620) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 663585) (lf 8053882958) (lf 663585) (lf 663585)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 8926511224) (lf 7010591501604692099110) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 138546787581998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 16845135932) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473749) (lf 990900779068473356) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384593) (lf 9060139036) (lf 7674566191972782178324) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 1080990361923141660) (lf 7969930296323065118788) (lf 90671650296583557193433100)) (node (lf 131955422724240) (lf 981901273039798326) (lf 131955422724240) (lf 131955422724240)) (node (lf 2023603) (lf 1022431475360464928) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 138547525812270) (lf 990883187553255446) (lf 14027071633)) (node (lf 99517816152213) (lf 8486466131094915432478) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 963882476215320652) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 124809065988156) (lf 3260675) (lf 3260675))) (node (node (lf 14563942553) (lf 131948912164871) (lf 7674701306558673305632) (lf 14563942553)) (node (lf 12819308705) (lf 837768490630152238) (lf 12819308705) (lf 12819308705)) (node (lf 57731273252903) (lf 981901273710936148) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 990874390789013516) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 981879282806915100) (lf 7010591507102250238000) (lf 55528894308389)) (node (lf 15638012103) (lf 837768494790950964) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1022431474018287628) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 6789077437138304417806) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10409a40d380a2034a06bc05101ad16662b7859882a7014c0a9415580a6055206ac05101a9034602880d0817700fc05d40bf807e02fa09cc041027105460298150a74f010409e45978ade165a2cac56f0b29164e2b785928423010c10842198086086210ac0430429085e0218216878301141e043bf808a0efa1e2c04507890f0e02283c2878f01141e343478dba0d1a94ec6d125391bbe36c86eea723010c9c8422b80aa08aa973c04525cd1be637c8018819f033c04c809b813617f21cfc3df0ae20e7c34653a58bea09c4137868d092b125424b8032a747474c8fe831b22054e863148582a73f0e741ee539d80ae13aa9cdc5730bea085414c53998a8614fc6a7518da31a15d489f5397891613229cac5430a7235629c9c3fd08060e829c8c07100460852374c6d10dd14e3e1b5836312794e2e2b4862b0d764e2a9c6c69904ca495e1b59256a717087c2c15389858a0a7a92bc62f0f331b4492b47078e0e1e629c3c6990c121b8e36886e2a70b0b1413582988edb20cc3b646e58da21b9294bc265252d4c1610d82af0551495e37186f3a60a1bca928d2570aea4942374c6e90f31136e26d868ca7071b5c13283630671203e179880f10661e229c0c7750f3d1dce4318772a6ff080474a537d846a3ada9bdc6330b294de6419880ea6ef18a42c0470d90821c3403547d38fa601aa9a7c06b269e080a9bac80d109221629b9c17301114dc627081d48e6b213c39a483990ae20e4336536f8fca1cae428872aa6db2cdc1a68b52a6d71dfc3fd8726a6d3041c0a25365a6ca4d9e29a85370a7235429b2c6db26c74d846d2853d1ab54d8629f85431a894d7e0ba8150a5f71e443bd4717a5f61c5a9aec371174d4d4e62d9353195d20ee424883b0cd91e1642b87848fcf21043f3471f909e1c7a9adc363195d4d664288716a6af05fc07e8088a6ab0d9c9a9c36b1735367e29c8d9ea6a31f64255534f8eaa1c2a3e9c70d10821f4a3abc8410ead4d364df89c301114d2e07a80888333060404441978332009c0cb534985920b1c04444cd847a080a262c4c50cea13329a3c39f0732130a98cc2e305c24c9a3f1c8490fc5207e2ef863b2632207a9a2c10101114ac636b92b08f471ec43d1481b9066206a986c6d706ce4c325f8c6d705ae0d9419c486197e22ffa379c8610f321b4c379866506714d0e9548852a6834c842fe533f81e6034299ec67705c2130c1dd8032a677184c05392a6a6730d6c92a5337880a0222981c21f05591d3e3a7870f8e1e01aa3c8c8410f211e563fd879490ab163c2e247078e0e1da2411c8230bbd1c0e38188548fdb218c3f64805810202140f347058e0a2012289c06b26060cba0abc11502ad143e35284c689e3143c04285128923123c248803289d713c433e84eaa66b18bc36986b906e21bca999c21f23e91b8636986e126224cc636986b70c521bca997c2590b8916162b48584845715bc2b9822aa65b1c1c40f85dea657177c4298863103d1fd638287f48fdf215c3f75329813e063c20e8032a64f106c20b8032a64b00bc0ca53238c360a5a40cc81910cd4c862b8857300651f3e41987cea63f181c230840f014e10b298ec63d10aa215c416531ba52220aa98cc86310554c5e30e92daa62b188c989c6d30de52fc61b38bf0a6234c14430481990922062987c5f10bda0d1a410c8210bbd4c3616b8338a617099416b8340a613180c983c6d10dc12c862468b20a60b218c429477590661dd2114c05504514c0e3c9870f90521c3a980c39907b90c46021824903de0852183c3070cee0c4297fc055049608a297ec72b25f721443a552f981c60782088c11302221a3297bc2db068d4bd633f92f38d1613a28c9d2f323260f9c8ca52f387d20fcc8c852f1808205e404452d18b1e0ffc96852ef8ade16442fe52ed83de084a975c30704aa1712974c30b0d520f0a973c57107814b8696d85fd0db606728ccc24b04920a5a8c7d2e1231e0fb48cc5187a30e0f9c1f29188a30f46441f69186a5cb0d14971c1f504e54b861fa83f123114b7e1fc83fb088d4b76122824122a20a3c89b52db8dba09ac2fe52d98302102c96c5133846e08f489952d180aa4b4296cc055049a022296bc10f02694b561218328a5a7043c0bc8134a57f10642fe4001847a0044000827704064afc15b52d1845a00c41ef52cf87f611fa966c64f09014b2e02b83ff01114b2608e803f026e12340ca52c7821e0c0409a52c5816e02e4961c61d052d4b06204864f0b8d02de01f80b6a57f1de43aac8510ea94af612492b8a5770dfc1c3920aa57301540f7822ca56f03e407d915aa56b0154125822ea567004c003800100d60f2c38487bf909e1efa374c70710a61ba2958c33f0cd61472957c409011117362e686e910a61c1c3cc88370672176c33645cd8b9a17443368339107621243ce52ad8fa2177c3828824a557061c0c58032a553218c3cc4d659aca374223ec6d305ae1ae41a0929b0de511de23b808108f94a9e22f840f08594a969288fc5084e494a94cc61325314a8e30d829aa52b159c350860d25294a8616d830ea53f02840fe829ca53b1a7430883570dc54a6e432879b90ae1e6a94cc0a705094a5e1688338a52b08042bd4d658a863592410c85710414a4e16b833ea523218c430528f8d4a1bba590c5270a4517061328263164116fe2df80870b81) (ReplayFast.packedGroup 6 0x52861298212a93f07a4112949d8afa171299bc045266d38fe01c803d1c7d526e24984eca93320343645497a4ba157c8bb54958b964c4aa49c713108552462ad8efaa91f037c06e915aa91b03ac0709012a91700e401e803b21193fce01c803d1fe552267958eb10afe3d0aa43c75b0e1520ce24a84ec90331adc99888191065521633f868b09d94a5e1fc9296a9072034433548183d2080aa3fc28f042551f672582f11d3d367e6cf8da8a8f7011401f844aa8f30d6ca3bc6110dcd51d60bd93a6a8e713dc0938483095551c607b80bea8df05c40aa546d81e20352a35c72b0e6d51a60488194a8cf049c17a4d1788be345aa32c6910dc94f061ad869b2781518e3059442a8c31c6c39747e98e1e1fa2a2fc0c520b51fa63f48508a8bb13f427b8d96a8b74e941a354598c1e1b9aa2bc261055532d6663845f19695156354868ca8a707f42bc545188161722a27c127150d513610086a10af1512e1a6883ca8931a6c37254478d6220eaa22c20105e5510e1d6857a9817302c22f8c18a8830b6c9d292f6a87f1dec3c8832ea87b1afc346543b811e00caa1cc611260d4f7e34e93dea86f05bc0a8543590324e2aa19c6bf0b291aee2b486bb10754ac631892b0a863166c2ca542f86b21a74372542d901a1b2a155c0c50c620aaa3d3c7a70e5a04a2a15c71310a51d3e3a781e0a8531c343915427810e020c28c542587321322a11c691275d50862fd829aa83f0b5c19d541d82ea0552a0dc0f708955066126822ea82f01fc04181e6a68306440c783452681505604083c0a827122c263541187060d1aa07c32925f60afaa06c07d0901502e16d830aa81305c40a8540780fa1462a02c5cf260d500e1358346a8030b6c34653ff84c60cfa3e9c7d308e14ff63048699260d4fee04c80d6a7f309ac97b53f784de09c424853f5812602da9f9c20d052d4fc642e874703550e6e1cd83bea7df00a417253ed90ca4fae3819306a7d313d436353e7891a130a988d3110dc54f961cc83daa7c7122c26153e1849e08a29efc3590dc54f7634d93aea7b70ebc3d7806aa7b31b1c9ebc7d510854f5618f8308a7a71c0c42253d1822a05cc0a853cf830214629e6c6930b3e1b229e5c77f0e154f260bc8134a78f025c06b53c5822204d29e1c70b0efe0af2964c60b25914f0630886e2a77f1bec39053bd828e4eee39a86fea67f025c99f53b9822a064a9dbc525276b123429153b385a20d029d8c4a70fc220429d7c60f260d4eb613283530dc60cf69a1833ca75703d406a53a181fe079a9c4c3c90b014e1629583c2a6ef0b0c1608088a6d304540a8533d8c221b82985c69509fe1b1a974c70b0efe0afa96ec4930a454b261d68576a58f13f436352c584b2171a958c26110454a5e1cc83dea527208440b48638b3e1b1a42bc4f90d8d2146171933c909f011497445cd8da21732067c051019d212620892b0908f00fc9624841848e4b7223ec36708f920fe2b493a0907b1b5c94b483780964da2419c56926ed20c630b93889053185c9c244cd80761332413c363261504f601f813c904b05e4963481581224b2219ec6d7067915de2b38576825300e409445818ad21602102c03b0409081e01d8206840700ec10143b1807a0ec21d7c03d075d0ece01e83b2815b00dc05640a9806e02a2055c037015502be01b80ae828f012c0a34145809605120a4c04b0291050e0258142825b00e409640c78092031a064c0490191033602480cc819701240654223809a088a112c04d044908860268220825f00e409743b5807a0ed2104c03b0411089e0268226825700e4095480b8dae4a4a1e6c04f07990f3e02783ce8797013c1e543d1809e0f422c1c5690b051dae42b876a8e87215c3a147cb90ae1f2a3edc8570fb5201e42b880a8e27218c38947d590c6205200cc82900311ee641487b88ecb20a43b2475990521d6238dc8290e351df6414877c8e4b20a439247c390521f523dbc8290f851bf642086fc8f6321043db476390821d8a39cc8410e711cb6420872c83db1ec40f6478b8f621e2a3b8c7b10ee11d263d887488fc3201c3f047d1900e1f423a3c8070e8d208e4198822903b20cc418480d9092211a3c3c8490f0d1f7642487dc8f7b212440647af8f5e1ef23f5c7af0fd51f5e3d787d68f8f1ebc3e347fb8ff620723d5c7fb0f551dfe3fd877e8ecf1fec3b3475b8ff61d6a37dc8510df51ed642887b48f4b21443d246f9909e1be23d6c84f0f591d7e427875e8cdb20fc3364751907a19b2389c8370cd9177e41385de8e2320942ef41ed8ea207b2035c71300d51c2e388806a8e131c2c03546ff8e1201aa00cc6ff00311c0638080188dfb1bf400c46fb8df6006219cc6d706710d0636b834086771b5c19d433f8dae0cfa373c6d10dcd147636a851c8af3159c2bc457b8ace15ea9cfc057273d4e4e2b89392a6bf014c9af533f80a24cfa9bdc56f26f54ea61248228a51f1b64947530180ae4c02991c26b2645055e0298156a5ef1b7497b52ed84924bb2972c09d25c94b4e02092d2a5a3093c96852d780824b5a95bc0f7256d4b0612d92c0845b0154116423180aa08c21efc05707bd0f7602b83dc87b7015c1ed43e180ae0f82117c055045d084e02182128a471b6c2914b218db62c8205ec03f017902e601f80b883f715cc0fd43a18ae20e8209dc041027504de0208136826b)) (q (ReplayFast.packedGroup 6 0x57ee2fa8389053505ce1c481729c8327146fa819f1c7127160d0960482e756c418082e704a605cc2b7857304ea08b42b786df138a3a2c73f8e7b1cce39a42bf86391ac92716b00856f2bfe57f402695fb1c82392c719857f07ce29fc31c89c503ba5752afdc04d01d600e40b195fb14fe0fd40d08ebd2c1b18e497455fb82c600e40758f2f2bf60f9c3d5870aac13007c03680b882e7186c33986ef02e65822b05c3012b6156de79d85611e8505ce02b85f50ade15c41fd83df29e60a7414d804304a60404adb8173011157f67538eb72bfa38c2b04c56f0ae20f741fe95f8ac0f023c069560583463792b01d5410c7957d6afa95ff0ac23bfcafe8f42857718e415d5601ac023b3c11b8eb6ac03091411d8ea0abf757ec78555ff9df23cec72195fd834229faafdc1a106bd57e6afb8e830ab639faafbc55f0aba3ccaaface470ac2390aaf9c1812be30ff428c55ef8e760512714ce4109aa38a2a8fc6012a3d29fe2b78a7eabdb05dc9d355eb8ade365c6c9cd8d0b3a364a687cd111a1e167c6864a81821e04ea53fca8114fe16942d68a76abd3310c61e8c478b3a311aaf3c59f1881579696b806f1509578e2ba8c3cab3305bcacc55e18e3e031aad8c5732b61577e77086c51e81577601380b8abb728742cf8a1aabb315d473b55d782ba0512aeac0e925d1574e05c95d1804e04d20b9c1732b9d35de2b78d770b3e35d2ae7c67b0d0e15bc2b883dd09dd29fe2b78a7f0b3e29e2ae6cf370ac23d02ae5c33f0bba1472ae4c5732b8f095410a55c59cee1294741539b8ae212dc1e1487d80ea01fc07d810127350aee15182ba90f321e443e808890ef21d443b8088ab8710e4ae0c401078156a618d8e4c950b0104ad44a818ade29ec542859d150156fe0bc93a6876b01ac3d783b4ab7b100407d843b090156ee701819f1c9153ce07d94f2ab734f2c15b55b78302022412b8253053156d607d8478ab67062c0c39320ab63094c10a55af82c608eca7f55ad8d4215d417955ab9cda39941778e2aab53043cad3c0912641569625d9474ab47102432995a1820211faacfc6230d5e4c4a66dc53f19b521561ff8854ab3b1c2c3ca92d4ab3707dc17254c382ea530aaccc10d0269565e0ba84e107fa145242ac24f10a9139e1cc83c289cb1394273868cab2b09341165593821a05bc0a9559183de0842ac7c0f9016d563615391d2ab17092c12c8596ab130b841378346ab0f05dc09a55858b324f842c94bab88d611945d555838c3a0a728cfd1b9233e0c74878558182f64b5aa94c6932a51506e07f941aaaff185423a80f7089955f630a8473076e112aabdc655071d55e62a18547154155de35c93129417282c50755758832148aab9c253043155c635f9440aadf15bc35f9454aadb132422084c6a8ab122ca2a556b90861b2aab4c1bf202d559e9839565a7a61b1aab1c02d04515586aa0863aaabf4f4c365555d8faa214aaadc07d02a1556624984e8aaaf0834a9755558b5a1b1aaa9c52b251d5546293928eaa9f219c40686c690db1e8c4369312a8a7514c2bc414182ae050488d554d8e3202a2aa5c0e5056e02a49ac8778aa93514c36345818d8e4f5c2c055478f0a2112aa2d3130bae0ce2250c787101a20ec17a84a10d95550e3649541901a20ba3b4d32d0ed10ba61748712aa7f095410c553d859e1c4aa9dc405078154e6311860508d618eaa9bc2630671282e2a18a0aaa3f188c35785ad2a3e4c4aa9ac297053a0b0c05c553387760e829eac86910ce4de440685790d9207f49ea55318cfe0c22a91d52310d154be16d92a1061205e409b552d900e20b2a4cd49910cd54ae2d6857928a61b22a94c5ad0aed514e4038844906b4de4a2947718ee220d2a93c29f053608341368032aa4b0d4c3735523903a18f2a90c69d069a1b8a5d8c53f0a862ec25d0cba1171b0d9c5c654418dba5102a8fd31b0c75547634d9306aa3700b4013814b106504661538220822f046408b868caa3312eca885517894a5456083812c88a317842f7844a889311442f38448888b111421b85fcaa270f941c9812b29de0ebaa88c177026d543e3ad87baaa1b06c4a56550b82e6093419a5509863a15fc11255078e6a050ca82c1b101a1540e01b80e70dfd54062c584df07bd53fe07180370096041c384872b29f553f60be80f1266d53ee0cf812aa9f3102c2e241ff83fe0eca481c7c70e7d23ae2528393075d0aee385877f0575239648188eb06ce2392a7bc0830a2d53d60808480a9e710f424054f18286005411053b788324edaa77c7af0e6553b60bf8516a9d71cd441b54e9810e01fc23f54e7822a4d7a98ec603263953961f5870ca9c7179c2fd8296a9c30cc41c754df8c36537635386ee887f10cc21f85fca9b7059c08384d5028d536602f80610d8a0caaa6bc43908f1535616f8334a9a710ec23c54d182361a32a67c02f07b55336083812aa99707cc10a54c9897e04daa63c06700c601a4101875b0e621c74a62c129001e02a2a30c06700c6004400a9460a98713840a954c18b161712a5fc10f026d51860549461025552f604880b8a97702740ca54b9863607a411254b780fa11e2a5ac12928d60512a59c64f08fd52c625d8136a95f01f428b44bd897a0f0aa56c08f01de0342a55c6610cd252a6989929ba5360ce2a53c093294b03ec05c54a384a2085298ed31d260d) (q (ReplayFast.packedGroup 6 0x20c03f80710ce61bbc1af961b024217aca5e8a850a5610f428c820904a2195cafa4209810601c42fa87a926ee0a5a0b9c61b0ce61bbc1af812103ae05cc104806d00de144ca5e852b087a1464afc451380de008400f861b0ce61bbc2fa86890ae60a7414d8215061604dc2939411033508262b8861b0ce61bbc1af8e332c3604840b985f50f521a242b982750d761e5c03e80f301f20a7410a82e70616043c09b93210976022c104891702d221047858eff07ee144a3cbc61b02e61aec2b886730dde0d7c719961b0242075c2fa87a904ea1b7c044815914fe0a3c04894bd150a4c84295843d020a04540c184f1099e1e5c52689c52c223b943d38e4a8f2f52f421e828f2c262a143cb8cd51da51e5ea5e843d150a06843cb8e4b07ea390a66acf0b1c723bb472a8ef9048e0fc402580eb0dfe0764a754a7f82b2186c0b986bb0ae219cc377835f1c66586c09085f50f521a242b7857304ea0a7410a82e70616043c0b7817b2642022c04b8209122e21047858eed1bea3bfc70b8e5507ee091c01e80e30d8a0124387879306560c6c1168ea69083068c7028dfb1c02378c1fb82471081245e76981a31be11ea6021803f05390d7eb0d812102e6186c33986ef0bea1a242b982750dbe01cc03d8081010a021c1f186bb122e293414e821505ce0c2c0878137264212ec045820984123c2c53f86552c39082636f835f0f521c6c1048e0501c602a2526c6890ce609d41478091150a0c249908105138a1e5c3d38ee51d220bc4aed47a782c6588c3d3835e938b1a2433983091e163b4cb1195da922f1aec13a89171e163b4c12381690a260a3c04894bd150a3a549908441087a57f4b1181151dda3be472a857501d6012ca43451382d2091c2fa8573053a39046fa8215021e00dc07182e7026e4c8425d80971dfe385c36280490a25245e35d85f50ae6068c0d08797053a27147028df1042a043c123816905ce04dc99084c10976025c6fd8e011bc6210601e86c50092037428947978d1219cc13a828f297a2a141848e2f088210f4afe8e4b1c6a390c71e823f05d615d40b480eb122e521a35dc5f50d1215cc339829b052e2a1472343958e1e1b143c9832e84131bd453f41218ade293466a932f02e6186c33987970dde33542fa8689149a3ae41858f33053a03e41c68e6d1c560594ad58e650ae2239473b8ddd0ade09d474588412bc63c441f886c30aea108429585292bb6082461c8c25185e3b6c27885190ea604842518395099e05d439a851d1c9a051c3f883150d753cce2b994a299ab186c33986ef0f2e293475c868902e60c2c2fa857305360a5c10a807f0106335428c4eb982f612ec28c4a4d8ae2186c33986ef0f2e23940b985f50d1215cc0408085010e3ae4526829b052e02e410a802729620c2a526c4070816021c04280810ae60e34788947f149a12eca5f4f118bea52f414e4eb98f2e101c1fe840b07c6021c2b8861b0ce61bbc47281730be617d434485730842112c75c830b042a0a5c1c68e771cf656ac73283931d163b6e13a88410aea0824a8783b09d73186c33986ef0f2e14ac27883fd0cf61a1cb1284f2994f03b406f8e1e91cb100c71947978ae2186c33986ef0f2e38cc043817311ca15bc2b9822d194e0e347364e33a70a0f02653c61b0ce61bbc0b9879711ca17d434485731c660a7465382511c8f0c2c10a4ca78ae21304b1283c3080a1bd41c68ca71d061b147454e338d12186c33986ef02e61e5c4728571051e57ec18496230dea0e34af48e8291cb17d434485730ae219cc14d8297088257ec973830b010e08523cbc61b0bea1bd43cb838d070a0a6c07b88e519ab554ca5e48e58d1217d41a3861b052e0a6c2b785bf02e619cc377857304ea583c18582150622021c11994f311ca391c7198ed31dae3ae471a8ee51db6129453f863906963352719d5fd0ade16fc0b69621009a3c447218e4b1c660fd4076960c9e2315bc2df82ed1e163bb436284a52bd5391e76f8eff05da391a472d5fd0ade16fc4728edf1e663d0c7238eb11d923c441fa80ed02ca013418b959c91cb57f42b785bf11ca3b5c75c8e351dca3b6c2528639184d23962b785bf02da311c7928ecf1e2e3adc79d83ef0542239418b95c4ac1f186c2fa829b01ee19cc37781772c1d5716076959c8f2f15bc37a85bf02e615cc7368e831cee3a2c36295e30f2e57acae28e2b2c3e58941168ca6ac4b05bc08681368f2f05cc2b786730dea16fc7458e771cda3a0c36295e3048e0fbc0b686870ae61274264962505ce083c0998131065e1e5c3f58509099e08b40a98ca6ac4b56641888ca79cce15bc2df8e8b1cda393418d8c9d1942167465355e98ade16fc7368e8b188f15bc36295e89887311c6215623ac4638e41758e2eac470bb41778e94ac433a9c1768e30abc739c473686890ce6399418482eb2bc5587e041820f274d587677c85611dfd05ce0b9961b8ade586637a85beac2f10f405c55db8ade576c5105615848208ec7465487a90e0822b09c03d00763a62b08c3f507e23c6ab07c10f297a14ac09b417387161bd40b9560581c603ac6ff55ff8e1a1c2438c94c58e565312526c56f1ce23a2c6f48e2b1cfe39dc0d2842714a229342cf8a4a82e7186c2fa817307120a5aafdc4c108820f126bbcd771af505ce30d86730dde05ccafd843d08ed57f601c803d1c79) (ReplayFast.packedGroup 6 0x53560bf80ff2c85030675f8ebd0226483ca60920d07fe42840ad804b00720444010802d005e0304a8094d500fa036437f870d0e6a1c64a8b813f22a6583407f80f11f5e484481e961304ea084aa8bc027004200740168ebd1d7e59e424a963d066953561ff815b009600e4088801d005a4b2c0c091fd25a21cf439d87950e1e57cc10a82e706514b460bf9153030204fe082813f036e58c40a184cf25a24e8a060c0c124254bae2b092108b1f01f419a40c19d7e3af4089920f298248341ff90a102b6012c09f803902220414016821505ce0b7ca8b87290e5e1cd43af870f01b25354975857d0b1e474c9d18143044e06c40609680a9ab00b410a83ff005e3af475f85c50b1658f424b83daa9830ffc0138021003a00b4017962b0922085416f86a929821a32089d0a102b6012c01c8111020a009c010801d005a00bcaf181132426213c90684052c560f0424e8491042a0b9c354812d098e55b439784391f5e1c3ca4ec0e72421213e0ad8039005a0e4ca4e80c389aa012c0888105004e1ca439787bf0e6a1c3c1e5828701b2030c181c1b12cd9044eaf194d52142056c0258039022200b475e8ebf0816044c90683932be61bfc3df8215109e0b7c18192eb0afa0f3cb24c4cf09e157ce09f8021003a00b406c8089030208a49d155e387d20f94909811324195356850815b007253549098113241a135c1c9840b009604440828021003a051cab1873b0afa1c3c06c808902fe454c075967caac7051c481c903079d0c0e16f840b004e008400e802d2ce60c0c2e284952879213e16f840b1d7e1aa418595f32cf1044e205802d005e58ac10a82df0226213aa6ac15b020a00b401794db0e6e1caca6a920d2c56127410a82e702595356a6d87370e56056ca4ed51705ce085210ec15b009604440138409080a484490695032bc63eba088c11123fa08cc11c956323a507fe0bf960c82235a2c010801d005a009c088849104663af475f821d214207fc90783ff2d0e474c11a91a5042a5304b1e421d82625a420ffc02d022a440c119821d05ce5a3c90994d5241a085419a91a5010a52740ff54d584661014b479213066a01f40be91530ac2484490a864f0872120210ec111093a0454881806900ca08cc082812d0e521cd4a6a920d0226484c10e8545050d044e2028ebf0302044cb3c55f3aade1712a6ac111022a440c1198ebf2cfe484c0c096790816044eb4785c529aa55ba088c11321425a2c08882e72be6483c08a9103005e58ac906967f24260604182c40b0a31044eb45811105be08cc0168ebd1d7e044c18296490d1a474c2c6822cacff13540329517094a1ca439787bf0f7259fab46c1c929595a2e016968aad13110490a4111846600b4b44968d2be6483c119968f0222484ab48c179066959ee0d896692cd9044608a9103046600b40178ebd1d7e08548d2823523a608b42be858d022242840ff967aad1f060419a41ff872601a426a83cf0f821cac3da81fead1b08cc016968b066a021435586f50b9157a61e795e907655a2e1199689a42e08ecb4156878b1e08b2af9d66b2be6157490956858ac248441fd83daad0708a48e9568181aa40f2b3fc06904660e4c1e583cf075e15f422f967d8b8a102490841ff80d20194a8b84a503fd59eeb15920cacf30604b3bc40b0a2d59d622080b8ace706042058514ace303dc05c52fd82524bf40f0566f81ee02dab36c0d1207959ae1c59152843b08cc39a87bf020a00b426a814707a215f410e822d23a559a60d99667822a440ab32c49d094a0efc906566387320fe41df451188061442b30c6c52cbf0e2c8fe565d87ce0f2ab2dc25b011159662139215096e4832a43c7950e7929360ad9487149905560e38154acaf06c40d994ad2079595608a8152aca7023c07780b8aca3135c1e5564f84aa4b2ab26c8b711660222b25c4070a2d592611c823523fa0c048d256478122211ab22c10f2961539602794e4ac8700740108088ac8307cc172401b8036007c044563f822204dab1ec30305f61a32a62d359298958ee20380ff08f158e622084b7077d58de027839327b54b3620492ccac6b0bec10a563384b6171209cc13905fa0c143465631836e575ab17c11d091a066ab16c093012a17f2b15c405078558a615380c6ab230924ac8562788aa03221afc03906bd587e01c816707e60d7ab0ac1d301a9532608794c8ac27023421380acac2303bc05b560f891613cab06c03f01ee0222afac407090157ae1f2839307960ebcaf4c7b50f81578e1f180810f6623ac21080b8850f13540a2427f84fe174414355db880a1722ae2c70b0f2a0ca2ad5c7670449569e11f83190651543e01580d2a96305eca5854eb846a07a41035487a8d604aa9f2c47f08f24e1630a844e81330264069537d87f24f92957c101255d170e20485c2a5cf00f41f7870e9e23100421c84c1077d3b6e35382149c8f135473148078af2201c40b4e438aba3d0a71cc097264138d6b0495a69bbb17d46ee4e1fac463a4476982f11c6937c606e8e1e9bbb0a74799829a9a5b18e473f4cd58976589261ec5a51b1129fe0ad8a4d820e050a4e2c59d1a59245e2b78c39187a169461d4841ac223c941f68f3a8f4f58549be8e9e8f2f0bc4a4045138ca216fa1afc70f04131cbc0954173811e0342090c5f50c3605cc090829d04a20a6a090c61b02e6)))) (q (q (ReplayFast.packedGroup 6 0x1cd408284d72c61030e096920f022a440c0258017242e030c90883f502fe030485080390222135c229813f080648341c983cb0f7e1f1c37f95030e7e03847d788372a1a40f209fc45309ae012c0888021003a58340448faf01b203c4a8192b3207a1c7c0e09626825b0454881804b002e485c061921107ea05fc0608111004200741fe960d01123ebc06c80f12a0640f438f808d0382115c06440c3880e5352060d0a102ca47f40b1966a802f428401080c3002e058c0b391530606484a00bc0c3025a03048d290a1020a008400e80172426102c1819153027e022428b80ef099e40f4b34821d106e599a10ec7370e5604ac0a5c49d0a3104fe2058111020a00b40ba818123fa0bbc09487290ebe08a48e993a3293d005e06195e3025a42840888105003a00bc09f812b0e521cbc3af87b9029608742109689241a0fbc97388eb075e483c00b83ff259621542e291d30afa089428a915301ba162eb03903c8a2b05c40be93a2843b428409695e3018600bc09f95dd0297044408280d901f6587c908413f893a12949069215080a11041df40c3a14204b4af18faf043a030c28a921302ce1c6c082812b0cde0444017858b029604fc1af83e9050f0f6c907413fac86484c0b380e301b6454c81e8171027e0a1c907471b822204141f18409293a0d7a0a5c4cf1f5e087409681052142030c28a921302ce04ac39487350cea19bc2c596430296440c0a2814709de06c401680d52d0e40f49d1966902fa454a2c5c10502ce04ac39795e3022200bc06c961f25ce484490685c908ea0f0228ad5e302220414010801d005e102c25e920d022a440c0ad812b0e521cd428a80890a2e0364267835f07da4844a6a963122a514560ad811102fe4b448a9920f07ca53fa061d0a11d7a3afc061815b02ce0594881921323fa57cc08b40c39f5e087409690a1020a008400e802f0256030c06c80e301ce036c8a99211207a1024a6a8089242605c4143920f0a2a04fa143d1030e521cd408280272a0a0a1a09fc021003a00bca8d83da81873ebc10e812d020a4284af180c1234a04440138021003a00b40178ebd1d7e0d7c1f180c3084204fc1f783e9241a483c1df84910a2a534209fd0a1018246940968faf043a030c21095e3020a04441af83e302561ca439a802f242604fc90683bf096e485209fc3e3020a00bc75e8ebf07ca0fb490792112a02535408b9153220604fcb1884cf2cf1030eaf1810502220d7c1f1812b0e621e54397871b004e008400e802f1d7a3afc0558013011a40f408a811d0236440c34680c32426540490783e7242203d4044818123fa0bbcad3920b03a60342061c10502220d7c1f1812b007200bc061920f0a2b162c1ee421dabc604b406091a5214200e40888105004200bc24e821d2426059c252920d242a10141df84210872484407383f30e1e1c243979359025202ac177808d23fa40f4a7e856122a5087624e812d0182469485092150816087488181750a3108760ad840b00720414a40915301c6087409482ef279e47f210ec04b08160444082802f0e521cbc39a870f043a4b4490783e507ce4834908829f88720efa10ed48122a614542679630825b0304850812d093a0a7c08a9103043a3034909948182fe1462606c21d093a00bc25283c324190c0e20581fe853f049424e803902220414013802f22a6067c7d79215022a5204881804b043a595c14f92132c724834181921107da1c3c39d96492bad0c0e07d843d294e211a14fc4a52cca1104906412d818246948508039022204140138303022a440c0ad829f22a6067c7d79215023a046cb2b812d2426303490794812cb20fcc1f79211241a10e4a52565982b6012c01c8111020a00bc387873b2bae133cb42548181b203aca5e843d2421303602583e9050e1cec0ef870e825b454cb2b815b009600e40888105004e00bcb1c920d025a483c1f28c0d017201f406c870f0e76145c26795d6981b0f94210843d2c6e03ac908412d9d7a3afc0ad8105005e540434684b90a324b440c0873723fa1cac177812c853f428418181152206056c06091a50072044475e8ebf023a046cb2e8faf242a0a7cb2180d901fe484460692130a32145c25c9659096e1a3490684df07da58dc9074c0d81fe484406c815b009600e4088810507e61c3c397812d05de597a14fd0a101820c0c08a91032cba3ebc90a815b0096469401c8111020a00b40bf817d242647f418382ef025a1cbc3ac829f0406520400b91d301865a1c90740c387d2030a14fc111014a029c38792e707e6483490884390a0a303214ac2950bd20a7ab2ec15b234a04440828027004200b4b0680f7016e05f413a91fd05de04b4397875929025a0a181d667043b102c9098167080a48341ff920f0726102490883e30102041401384d5043a1efc39a965d050e115418140c18182599aaf9c4e32cf1578e016804f009a483cb4391d2a983129428c9212822713841ed40c1a14204140138ebd1d7e044c90783ff2982483406083ef07da484c90894d522a6578caf980d3207957ce0ad83ef2426007408283ed24220ffca6a91532bc64b2c96887371d7a3afca8b8faf07fe00b401783dd0b1211e4109828d087d545e0469516abc706dc1f6921100c6056c07a80fb207a3ebc04695170e421cdc064853d2c61545e0cf806326b21cac05583a729f5) (ReplayFast.packedGroup 6 0x4e9636e93a4873f015c1cf486d8d7221b2b2bc07d297d53461fb94d099b714e466d551b80ee546aa1bc10d286d52ae12d94f88ba7174ca5555e385ae578aabbc6232aed52be0b294ae8fd714a43f5561381c2584a3cbc2350f2d38d601f8e34a9f7058ca7d53cd8d624f320f6c56d03d954060ba9500aca30954a7e564982fe592ab1ac2532c6953260bd94c8abb70954aed563984b65a3ab18c24f2d0d589e2019638aafb105cabe487d8bc621f2a94c6012a5137762f18ddca8ff0944a3f548f81c2523aa46c0ed291920fe35b883e906f056c41b48278dae209a09ec177027920960208824ac3f037c15e95e1abc21ddab08c08f2c21585e0bb94be89cf0fe4273560781de581a9cdc4032735554e30c9552abe70fec9cf530187f24c02976c04325d921b61b3886d2619578e131836706714ea616f93a8ab4f067c854550d8f46217c37255098b961744a54419984ae0662a82c2510421540e126858d29f154062718152a9ff03ec05f54fd880a1712a6dc6bf0b2d026e11d857503d2081204cc0f301a6026404d54d988ae070406554d5880a0f1aa68c24702da1c32a67c6170cad533600683aea98303e42c55461a8c2531aa57c2ef025d529607d843d29794abe12c92aea93f027c04e85fca93b10e425b9662a80303fc240451581f614529d4c2dd00654dbe0f793a8a5d703d423c52d188ee14ac37b52bb831e00ca959c6dd2801483e2078428a3a713fc3658663094d3afe2b8856f0d0e19ec2748c0d87f60f722a4cb0315de1524583454b8a9635442a78da48a9715542a58d5a949b131426186a925ad23ae04094ae909f15a4310932c8fd7106430c85230cea1bba3f2d2f70d4e17a437745098a12111a2bdc85b26f215ea3e3c57107851ee6337867f06151cf61c686568e6303dc2c5c091016d15f6132847c8a13187405b844886bf18cc2c943038c66195a14fc107149904661f6839308a65942089c15b299900760178112802f599c00e8017010e133c04181190a2e484a143c11d29a1046600e84cf002e021c01784d5050d0446046835e819b1b14284401d820a0a7c8fe815f002e01fc00e91530106079c0d881450e761c9439e87950ece15f481e8087022200bc08790a10396482c18c832905de469412491d302320a9c00880cd044e116c181457d803a454c00b84bd810601fc1e8c1c903cd0d7e06d80aa853f00748a992bb002e09348e98253234a07a412d9217010e0444017831d053e1cf43b382252a120c0e2be83dd241d0a7e082814702b6043c85041db851a17f200ec04b002e01fc0888027005e057408e811b021e428401c81db242203ac00e870f0e7659ec41b41db821e42840ae8105004e0c0c39895d70e6e1cac095849d053e076c906429f893a005c04180872981076e00b8087005e1ee41df412d887e02e2061c03d07da1c3a00bc10f002d03061fe8088803b0f8c1fa83e7242e483c75e8ebf07da0fcc9069213097a54043464017822a005c90b80c324260fdc06090a102220414881804b003a04b490684a506be134c09587290e6a0fdc1e888370d8a076cb3591fc825b007488180c3242603048508105053e04b48a9858b0256158439492110e6a0c0c41b458b8b161004975458ba42a00bcb32843925d50a7e01784cf09aa483c1fc83da825b009c0968faf01ee162a096c29f241e0fe400e91030096005c90b80c324260fdc06090a100720444082802f0f8e47f40be964301b203c4384835f207a4d6409647c7a41e0fe41fb8105005e1b141e8849d07851ee621c921487a304ac9b78508853f0074881804b002e485c061921307ee03048508111020a009c017829f07a2536c39b87350e5604ac90a96751f5e540c9088401087259921e8c02d04520f4239fd20b063247f21e8d10323a64e8c18e92ba853f0fdc01c8111020a00bc04080d901ee03c4a72835f1f5e40f438c812dacca023421080aa803b440c0258017242e030c90983f70182428401c8111005a007490784d5053e454c39f920d025a036407880ff0dfe40f490887bf08aa0f442bf96828e7f030c90984d5002e485c1fb80c1214212941c9884f234a15d41d987b50fca5984284412d805e04b49088401242a10e41e04515887602e2096c017242e030c90980c12142009c09685151f5e162eb3a92148a2b005c90b80c32426012c1fb80c10222041401695030e6a051c1148514825b012c1fb8111004e4854b3a8faf2a061cd40968836853f0a7c909401d8186484c00e83fb0ab64842096c1b103cd0076881804b002e485c061921307ee030485080390222009c010801d005a533c267829f22a620cc35f822d025a1cf439d873f0f2a1c3c3f580d9011205f428a91fd29b21b140938508825b0304850812d106d0a7e013873125d504b60d881b70382454ca36903c818704b490880c30abe454a096c027025a04fe07a80d2825b030c096920f0182005c90b9153207a0374b348049005e009c850873107fa044490a813f07e2483425b829e827f00e43a7412d8186454c09680d901c603742c58fae825b030c8a9812d24220c0c01390a10e6204fa181c1b106051cc60cf8faf242a1c6e07d96168607009cb34903d043b03d4068413f809e044400b921707d60304850803901861d3c8a9412dacce013c0888017242e0fac06090a10072030c8a980eb0dfe)) (q (ReplayFast.packedGroup 6 0xcf4b9c531184ca0d3c05382b106721c1cb45530daa124c422ebc8530bae4aa498657658db65d94bc25467823e0c1a9a7c69528cd140e281934eaf0b15bca1e5783869e0a0abc0c8650e064ff2bbfc321024e0d2c17a577d8dd20ce2aa4c695075a5522b7fc6030da21a54983942b10b621649bc880d2dfd51ee30a947aadb71a54b6d577b824e0d5485f45d98bb25de63f69696aeef01f4165577585b60c3c087952e8fe71fbc242851d0bb21fca211c6050562108c14043b788e60edc223542b8ace50ac9fe546786420b3c1ac9466aee705f40f353fba7f60314827533986e24ce2bb8c51909dd5dbe31986bf2e295a1e4069686ae8b5d14acf5765aeca5c7e16e96f787b24aaaa1ec4932879174e190836705ae1abc36b971f0ba65bdabb6c34f2bc55d36ba6959eaed7098c4365769829a078cb8e5767805a064a3c1c1270e261e0abb2c6bf092613cc2748593029a0c12ab5d53d2ad54fae9f58844aec70d5c988576181be4ba2bafc26526595bfe34a85ad2dfd55262d695492a511e0e3c182f4aebb106429492dcaeb7087cb7a5759a93e066ab72c69509065b92babc2b11d9d59c60489670aeab0dd498957238c325c8aba9c6b326a152a61b5862f04ca52a2ba8d49f03254d4634a848309f21c4c9a8574f8562548aba6c5ad0ace1abc369869510d2219c9bc880d2dfe20eab4ec2b10c4e16b4b4e863cae970cfcba4d2a910115d1e0dd904eae8b21943cd9536a65b18c4207932c8d7b104c35e57438be20a6aa4ad495260d5a06b3f96810a455d062cf883eae7f185c14d573d8b3e513292bc35104c6184492b54058fde1c0ca029696ae77099419f559d84865672b9cc3530dc95cde20c92dcae6b085414a57338d2a120c27c86b32e633bf441d550d869a5432b97c60110455cb633992ed06115cae3059442ae5317ec20e841f0f5200cab93c49303a213b2b92c04300820c3aa21c31f075a1a543de87dd28864b240fe86c5060e047c25757238a521bba336c6d30cd95c863179312ae3f1e74b8f466d8ba619b441d87a32e3f219caa245d38bb6174ab8ec1d5012e034aa86d50d10795c6e2018518ae3319d4279547b80f6011401f807527ca51eab8bd05f225206cc8c153bba7760512b6fd49f2dbd5c56b509584aa7b1ad4a9e56e58d66524c42b52ada55a483a9d8c4ff0d2a5b942d693b126f2198c42586c6a7631a541d693b12dc95c4e07880ceae23189cb0156db89065b6ab87cf8922ea109c8b8570d8d6a3172a23c569288d5c2e3c5885eae1358b405e45cd85ae1a6c2e65707a7521a322e6c4830b995c162ba83b0ae070fd43865701875a483a35ec6311045173635e85ccadff1b1c24f9528adfb015402b8598adf717ec14c476584421d9439d56f78d6a5bdab7cc41108595bde16784a0adeb18842d286b10b055bce2ea842c895b00e401e84acade3107c20e93a90066083418456ef823e12aab76c60d0aed5bae31994ce8ea3129c3f08750add34bb418348578d2a215ab73c6251ac55a8e34a96a2adcb0eb4a9456e38122066a85cd171033e42e2ae5c7ed2552572ab70c027026d215e35988568ee31dc431f56df850e066a407c08501061722332c607040216b4a9585790cca203ab6ec6010b5a18ea230c4610c7554b6a96863aa713206c9c456038c0216b4b019582a8631dd440e82a90c7a086ca1855d7a776575a380c75b0e0159ee16e967aadb713e425544a18d2a1282b6cc48508261472b6bd025038243b2b3dc2692cf55b56021803f0529108e211863eada700ac0178192833b00bc0ce52bf8c2a4afab68c6bf26f50a0e053861305055b3e07c80baad9b094410956cba17e3f340cf9178ad93406c0e090e2ad8f43a40e09020ad8b405c0e090dead8706948bc56c1a046070487556bf836e06ec8004fff9ffe43740e090149fff06dc0dd8ffead7b5ae40d296bba0ca07047f456b99e9607047b9444382f252fa21ac435088617f2a95c6012a553dc60d081a31ee15ade208851cad6b58b405c56b38342068c7b156b18d6a28e2b57d53501220a72b56d52d0c795aae07c80bead5317842f78446ad4f100c1e156a58c4e18f2992c02b26495a8e35984f90d955a8602b83d900655a7e07d858aad3b54b4a2647d58faa20aab4dc5a51b915a6604f809108995a5e242851cad2b014c02881d4a89f513c6245693a5ea5a469af84f2ad17181c14148498892113402293268fe71b5424288388bbf10442ef88230f461fcc42448358b5a1a4c30095232b3e0abc4348835052d5a2616d9689021e4a84a50830aad130b6ca9782130106094c09b830aa60b18cc32b930526f554c63379530a7e709a49f95687863e1b22b42c5d726255a0e30486990af15a0620f8032acff126420e8522acfb106498b567b841a07eab3cc6172cdb09ac14b566b8b5a5266a4c959eaa47188c300959f0b5a548ab34c59f2715560e35085ad2cb1528e30e958329460a6ab33c029005a06523b4c2b104c21da41415543aa8618f2b32c02904d254d2b30c0a706aa3e62b2fc091017959762d6965e900f18042ce88072cb9597e1b896592907520cacf5311a6224c4aa90d5212686512ab2ec59d271554de16883492a6d30f62d68c3cacb30c8435a86c8a8b71b74a2d53418dba4d02428c68b10a1545e0b19516ac6f0f94b1b413982f204e235dc5e30d75) (q (ReplayFast.packedGroup 6 0x16c4192854501ce1f4aba2c9eb13ce1b6c0c581872b660cfc3ce880d2e8a4c2aba6c9c3287a07ac2ec82c52e9a5d9658c85451ae55d3630a93f303d6279c0c581871b9e2f8c413879f103659a4bb78dd4ae8b166c2cf8dd50c661afc2c996d1257e07d4b5056dd875a5962b42c54514c159ae42d87cf2cb15586a1e81eb151a29f4ab093fcaccb1a541d689630f9a2164b2c93af1ae5555616286572b6a0a6aa1ec6f51387270c37b53d38b3e4f4a4e1d665138650f4b4254078102501aa1ec6b509fe55240f58d61961e15146b149c38bb25554b3286b503d613fc2eb975d1386303caa48c3e93871764b3286b503d65d7424e86a72cd65a14302846b1ac2124c36d89c3137e37242b7943d2e3e5d9416f82dd0bde062c95596a127260f1c1d05685acd617640f5975d1a5559ae2ec96650d6a07ac27f975d0c0216b4aa4897f109620743f98d06accb07acb328dcaa55b103c956566583d61764aaa84ff0bae312435397231a621a5435a83ad0c16258c3e68d6d2cb3117c90755418c0216b44bf95410fe555562ec81eb2aaa2a1c54686032a3a558642992a9104e283aaaac6b52eba13fc5438a532a9229f26b0c6210b4a3582aa3d3431aa917660f585d914ea1a54aa386f51b8a0d4cb9c8853255235545ea531fa63e356a19dc2d706ca0ceaaa3c1eb0bb236fc0f585d92aaa36e22ebc6950d6a0c842eb95470d95555627f81eb0bb21ad4a5ac6010b5a25fc425881d1ab61fce31284650c75176634a81eb0d6a0b5c3f985d928851fce3f981eb0dea3572a4ac36317091fce35a81eb05ae1a543f988452616354c2d694938a6e35b2a21c53714c1176624286d72e72216442985d910754f5e406930aa7a74f4c9855383a7fa5574b344d898d6a1694bad8d75a7ae4c2a6b0d5612615357629b8d729aab0b5c9c14d538a6e358a3a8c6950b5a1d446984d0d989230fc681c567292625fa612c10729690ce61328338982f189423296dc982309a41144c0787320f025e0c67f09d9263e232863e88fb11ac302863e83d707ac23e85430afa2ee22e5c5431ac111f616b83670d6a1a444c785cb0ba211f24c7c98f260d2ed629c8a64908721144218703252252524b1c80d12c52c8631b86f695eb1aa426184c7077a5e32524c1a120d927c614b829b041a26460488032931f214c94892a92d09258e27f94430d9507ae29c81ea88df1a5cb2c4397841a59920f5c36713e2567c434937908de554c24e81eb131e547ca94846b007a258c1cb498f83d6287a4bdc45f1aa911be29c836715ea567c432879b149207ac531898f13225db45b0897b29be14b42108d7f072f0d9cacf886926f2219c35a82d70dae159c34995232cd6547ca94883b01da0c94191846f072e4f6a4bdc3672b3e219c406897a95eb14e452481eb15731bd46c04a4983d629244f84a658a86295a524c36705ae5d3429c8a1f8a86354a4f8c6f513e1265629c899493e314e40f589958a8635524bdcd7f2b06308a0f5c1eb111f149c94785e716411c06a94897f074613d426145d3a306068c7ea41eb8dea07ac2e987eb06ce2bd44ca951f0a8e2bca2e9c1eb06ce174cacf886710ca20343cd87012e461a9c608941f2b060d2c532470186ce174cacf8869103607ac37a86b505ae292438086a7111e13d427e897b2a3e2656232846b19f925ee4ca89931aea2efcbad971f1b11223eacf886b0e0a21943cd8867101a21a43e7897f1a1a223c4bd497f8d265552380c3672b3e2924433880d0d6a0b5c3809583069625eea548bbe8e03301c9868c248ba707ac37a857d178107ae37a81eb0ba60d9c16b974d0e01223e302888f0bba0d02380c5430a8e2b9a2e9c5d30d4e5c8c27f86950d6a1c04433880d0d96150c681972b1ab91c061b393130c5a5e4a2e9c9f10ba62ae20f5c70103d5223e2358563034610b2380c3672b3e21943cd82d72e9a150c4138bb48cdb150c5da41eb8e0219b437a86a72e460b9c27f869506ce1ad416b86d70a86340c6ae897f12f61d4424181eb26264cc430f8a1e911711ac60247018dea150c60b466d8dea1c04353972304c606c427f869506ce1ad416b866d0c46567cba6860710da21a4433886b069e207440687051496222c44786cb0d8e11ac19283230b6a18fc2b180e90e9d19b6131866d069e299e2a18a5a8cdb1a541b386b505ae21b4336861f0c5218b42418a1f9aca25f46a589812ec91c0613182750dea0d9c38086232e8a21b42a197908e0309d450f87009493299c532930d14912bd62a38af4af27151c57449f195720d2c2a389f09573151c55c4c1198223094232951e982f0d9c16b8c170ba60d2c52d974d14b1305e60c974d182d5e4650b834f16555e3e20184caaf1b04cc044578b8746132a598c6930c1615e2501ca1f16620d2c5014a1f86920d3c50f577f8d7e4c02af1c4eb09da19bc35f930109914c36235951ea593199c28e47018ba60d9c35a870110ca1e6caf1854316551c06acf93130c5a30622ebc69505ae5dfa2c7c2d706ce542437185d72619099e03f858e83d7159c34a886910ce21949bc883b0f364b24a318489090e0d042d981eb0406099c3805685ad0a0d02bc4c5bb0d7e18cc1eb85928ea3159c1d687508afb18bc2be4d598aae3562a2bc2b128ad5c7e24986db0d7e5e14b8f84e8af0f094cbb4c3352d1701f4bb4433d86a6) (ReplayFast.packedGroup 6 0x363c0f5933519a6219438185d115e60de49fc83248ba31aa40a08d8f0aae34f2192d43916c50506192866d02810c960a085470b96050431786af10464c4c43287032a3a180c2ff85d128921a3ca1c886b0e0a219c3ee88690eea13fc42186cb2616091c2cd8539064a0b9c33787a50676599453c930526f6117410d8563055205a4074940e8f4b1a3c56682470b360b9c337883f260a4dec22e821b0ac60aa4156816901d20afc024877925d21e941f8835d034212ba41fcb0b19da06346da482382820dd41b583710282150c29c8ae718ae063464746f3889614ca0a0c1411b260de46b045ab868a4d04b57820d2651050637983250b9619bc4118cf125ee17c458785ab028236e2411c3371b251bce6c985cb0d1e4fe45b6943910a61fb40c68db92db2358a2d5c54f1ac505069fc8b6d25ee09c4ac48b0f17b226fc0c78c9f14fa5c541b7835b028236a222cc62f04ca0dac1a986f32cc90c965e685cb08b229dc22c8bcd0b961a3c2c2863709fe0c946c985cb0c561ac462b836b26262194381966514610c9631586b10676087c6c9894d12a220fc1b89335108616ac2d486e110d21b2c2e886110eea0c922c2c6a70ded11665e685cb0d1e161422c86af0c5e208c6d989a91356323c1b89335043e21a443388650eea206c40687032eb64e2c2d585a909fe5474a1c86cb0ba20c9619282ad2ec20aa2411c6a70dee063422c88230a8e2c22411c4ff0b9618dc0c68bcd08b218bc357868f10460d8498988430dc221a4433930b0d96174430887750fba16ac2d48a91043e0c9415682a90092037c9748acd807200f42574a918a8e2b32411c5cb0d1e4fe44118acd167e0dd499e482386e21b843088547152111662c28bcd0b961a3c6e48db9104606345e685cb14fa2c3c64f836f1b92087c22c81d916da4fe416283852cf2358c9e392bd018a40422c2c5390b0a14ec58748239b96365c10f8c9e8b0b14e46e485cb0a362f3435386a906f24fe4ac48a7d16da08c41ad8c9f043e14bc8f64459843e18ac35885690da2184413093c110b61dd440d8823055a161422c8d6294ef372467586af0c5e0dac98988650e06599453b4bcd97b214e45e68b9306762e8c2a3818d155120fe35893d9107d365e30196f52aba4c1a2e5c6a71b9e1a9c2e54d93993e0cec6784d918c4a189c5dd4d8b9b16365c2cf8d90987b30f46c9578d812e4ee2bc2c3fd07bd5dbe04b8192aedb0b14b9f565b8812596a679c6f508ed3316679854319895d36014802d03355d16125973d83ea08a2a78c7390ec653c2b9cc08d018d5bce34682870a3e066ab76c17725ad51ee29b8c1ea88f1064a3d45838ab648da24fd6f30c750c4e40686910da21ad42cf93cd0d8e5bb42c1849f0626511ab99d68326eb4dd49fe57318efe0adab96d6f90abe06aab82c41110450ede20b83b6adcb1834b9e56c38d125cb2b32c69b2e7158d61f89704aac3067cb6152bf8db64afaa6cc0e129b1546e037951aa8c71b6cbc2469f8d3e518aa26c60d289953760f99634a7ab1a4c9ea541f8b36167c2c98dd4a7a701fc2e453518c364a3a79fc59f1b951ba6374941e9e635c7407981d49a1b0d2c1a78b3690770d9455847f78bde148a3f8c40708f11e8e1b283631561176e3f887f710761e8c2ed833e93cb0d245bd475183ea08c22ebc5a50b3e30ea19dc33b0d2a07ac3a8848314de175cb9c835310a64aa46aa8bca8baf1d4424185d7067607ac37a8db08ea30cec34a849d03d61ad416b86d70ea227942788d0d2e720d4cb9988589a1b1a54a158a7c93cb27943a881eb13d12fc62b786330cae58b4162958e93d314f46b949e58dea175a3a8c4ff0bae0cec34a849d03d61ad416b86d714de13c437a8db12e720d4cb9888588baf1d44241833b03d613fc53785d7185a1ad46d589e513d2346caa48da893d31bdc400c5290c3253723a8c69503d61ad416b86d7100220ec3a8885913d1200624e84ff067613c4400856703d634ac6e5846b08ee3cc2400c4ff0676127427886f71e7e14a42b38bf103d650f23a8c4ff0d2a07ac35a82d70dae1d446ec8d031b9d1d4627f86950d6a1b5c16b883b10022fc49a896e50676127427881eb1a1a1d446958a7d1b9611ac2b181d7033e0684a4b8fcb294a498a686c2d70d2a1b5c35a883917e213fc34a86b5108a1b2c19081eb05ae1b5c68686a72e464f4c681943d8a6a36e29e9c1eb0a6a36fa5f8c33b03d61ad416b8dab0dae1a5427f8d031b5127a698397390c062a1a4f2c485090636924e1d3d327f917660538b5e86775584a1e869503d613fc2eb833b189e0d4cb9c8853255235545c2433b938613fcab0943d0bb21a5424e81eb0d6a0b5c36b89e50a6627a41a9973910b6216442987cf101a4aa4365833b1aaa0c941918bf1067e17441318b5716be5b745b64bf18c6e124c26782750c2e0b149f996d5242a3c0c15c883b0ef6122439c81452242014c08a968093d350f44f281eb0d6a34dc6e7860b2cc927964e195610bb21a540f586b505ae27941a9973910b2214c40692a926160cec6aa89e9067e098c59149e995620b14b6a86db067e2f64482825f0b3e56cc95f863317b52796ab0943d03d65d345bd8263069e373ca1e81eb13ca27a421084ff2ac2270c31b85d90d2a1ad416b9745163207645f8879d0f422034382874726161b2c2b181ab0b66))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c0c88b75031a18741358b15031e4bbc6b6967b2d4215546d541258cda05042d683130d52366419d8cf5094e27544e884210c1216cc2d8868f0dc621743828747035206ac27f81250ac6039c0c687d30a8a2c5216cc59b191e19bc2cd937b083219c430a92ef03ea015c25383130d52117416c83d907b6266c6a192ab0a8a2bea1edc1410c120c4c33684ff2a3a21743828563013a0f6c26c88b3031a257c19d893c89b319b41ec805706264aac95d8ad906762b521edc1d92d090b66354845d094e0c4c1ed82d915f6350c2aa8d7c85b3050430483130cda13fca8e885d0e0a158c3e681d905b22c0a1edc6750b3619bc9bd84190ce218549779575087a11cc1ed802b03ea063426c82728f9b29bc27cc53d14c113669b78830894f19b435483130d4e367427f866f028213642d68dd90b36167c6ea937b0c6619cc27c8dc51ae6129c15992bf03ea279c4f585450a7a2c64b7b8db0894f1aa418986a71b3a19b40a0868f0c160eb4b6e87cd0fba129c33189628a0733ec19d8cae89f30c4c3538d5c89b3167c2d68dd91baa18cca0f4483839251b2209c389060d0c562a28d5a85b31b44241866d0d6613e418981410d1e19bc9fe942b10b21f743f1880d2db6215cb51897f023e166c18f830726de165c9bd83c919520c5426c42b5a5c64afa159c3130d52344c33682b319760cec63542b38d4e0acc1898d3685670c4c5d78ac91a46294c2098a7b15c21aa4689866d02821a9c3478c6b05660d6c29981d9070a45e2159c6b512d625b44b7897105ce2d5c5658d310b5a189c98e96ff27fa0ad415982d910b621649bc880d2a525a0c4bf83ab0a052b2e3198ba4959329ec1898ae1154f153c6834a7b86f2104e1898d0706261aa4689814114f6348c20993fd2ef2214a53dc31327f22d5c53d818d154e294c1ad92f727f62eba53dc3130d52344c53d83130282348c9fe88530fda5b646834aa7831a2b8253dc313031a2b845d7836f18d50c4e2a3831294630dcc5c44975a1723f1a2a9c6af12e90c4e1898552914b07ac63744598a8614fc65f43138cda2294518831303d6150c515845917150c4e0a088a5062606349fe8853252229ec99a8aa58a863142550c543198d29ee189818d1387150c5cf48a58626063435388a50a86332a452c66d0d4e07ac2a18c788de3325466245538cda154c0f585431589154e4e186f1062619bcabc836106e22294560819125ee063cac485f12e2a2b242a98ac493871a9c2a18aed0cda28c42a186af02821824a8e885325224c4c3178aa0904714fc2a18ae28de328c433681410de2208c3578a7b0b3e4cc49eb886690471bc4518866d02821a9c4e1882294f714fc57f48238d5e208c56549c386e214fc55246f1946219b435781410d4e2a9c565882303d61bc2411c9c3159d1bc637883130cda1abc0a08a7b06e22b3c56093fd0b3e063c42d9389104529ee54d8aab146219b40a08a7b15a7216c42c881b101a5d0418b93cc95972b4c1b88aae954f1a9c5658aa716212b2e0a08aa7159e33ac5554aa78cda05042cf86af0d1e19d43378ca28aa331c40f58cc086270c4c0a08aa70a9a154456593fd160b214c9488ac5266a2a82565c6a715d92a9e18986a7154e35645824aa7862619b43578141154e2b2c6738b90954f05041898bb919d62a9a5dcc55719da2eca189c66d062607ac29c854318e125d6a41897e8b03167c2c043138d4e25d41898bd312ea0c4c2a686a717710c4e29c83130a863302189c9750a7228c433681410cde23cc1bc92f72b124fe45058b91030a06242f88b1f2782216c42c937910360c4c5e79715178e154c5d943138c520c4a4bac9751a7b150c29c8cc092eb14fc4ba4c97a5224cd24bac3792b1206140c492f70be228c433681410d4e1aa427f852f0a8614e464b8975190e13c41b8927492eb19bc4ba9714992f08c469e8c971b760dc49994d3d8d5e1824a8e885313864a4499a8c9094631aa42a185391a76150c2a381410d4e1aa469e8a31031a1aa465e4a319462214c9488aa3266a2b1a69ec5430cda07ac3548c6c99db0504675d7812669339ebc08cd38c5e5d52230c5ad08c1328e40c93310792219c274880d27d1327667381eb192d32560f58ca2991f1854339866f0c664dec95f97450cad31f60f58c7c990332f40f58c6c979b332c0f58c78977f07ac63449ed86ea0dc44f64ba58c2e16aa5b1c6750cde13a2585c34f16812be60f58a3694634ff457c46e98a863532336c68f16c619b40a08609161628c43748a9096c728c42a18cc9146214e42a18b63031a355a5b1ca31167f150c2a38aea961728c4584c54314b92a462a18c7694632a446b888530a6e370c5f092a91462151458b4a918cda1aa46cd814114f71824a8e4a799b8629de29b8d7094630634656882719f1163e1a8858e9357485482a82a323d926a65cc8367174925462069696907f0eb4305883e8cdb1a9c3368dda929b49448dc483f88be4ab2336c6a70cd9208e33a866f2d2213a2374c35306ce1ba23d2c367192919b62a18d6e8ba315146b845cb8da2159c35e885b27f90cf60b192fc8283050464e814117ae05042e88cef04ca0d8c2e5868f067a29ea2e8c1411b9a05042e88db7031a2c342ab8d5e8ba305045eb86a91b1a172c347940510ca4cd46e643258d72163a0a0c1410d5232045df85cb0d1e) (ReplayFast.packedGroup 6 0x101c28c4d59880e4d2a676d13f22be09e47c94ceb8e76052244dc89b06aa2472673c35706b621e2651c4ff0d95143e245850e992f25842a18946992b01cc037851690c71ac44314c8facfe4aaa17bc359285e5c2c17b4bb98086593a00ec3fd003a530a574c53f0a723682550caa115d12e96029805709e52ba65d28bb90a862ba25dcc547174b2c542a28d6c971319fcb494aa1831a2a824bec54312f92c469df80c895432a8467a4affa6421b6c092868d09321234aab8032959f156c8bf4acd86360892060c05701812b2e133838e95932b241b9837115592b265cc837515a129ee29486f693ab5c8c33b834693a3186c37749b1a4aa3f540d290c4935f375c2a18d6a93374c0427542a98c560aa23c1c6d5090a1a8c3c1496f8c225d8a371c61106b61b8a4b5c19f1f89258e30d955092a3049c869493f8c0a189c1588771050522ce1fd83de90af049436d85f3083e5c1a373c5672e5d173e2b3860926564e1a217c8530dcd10ae21785cf085520fe2b785c48fdb217c9fe47e3992e214a3ccc7990fc6197c94d47e3a62619643cc46fd86ce55da368c6b92a890aa61b18d55043e4e0415446b3824a4dbc114824d06111aa612a82128d4f084c184468fa7e24a72336c2011d2d19ae20e83a08cc7183c9ef433f867e1b8a2e5c4ff09ee36ba2d5c09703a9164e092804300820c322c2c12505b65c94ab842ad824a0b6cb9282ac867f4d0c19f45778abe49ba02ec72d0dfa017409444a78ace20fa230c6b50b3e35d4b34431384d64b0a155c3ab0b6215da0f6c3532ef906be9a193868283159c253882b08c104960f686a906263214354831303da2f1433681410d520c4c35381ed1b3a04942c98d1314d216142e5938710b2203434786b50d920c7c42d93792d0607f442992a910361dd43398d552cd233646ca8633060e1f8c08f8b6504c216ac0c681af15f60abc1b782ab1a8516ae13081410d520c4c35381ed1b3a049453485850b964e1c42d86090da2159c6c386bd1a8506be354831303da1a9c6ce85931a2616140a081250d1e19b453485cb270e216c9bc86732d0607f431987e316ca21743a38859101a266c337818d03224afc57d826f0b56076426c8d7d035e5a8413c80168b970d4c1ad8cd916ca0b14b3c85b383fa5cca2c9c6a9062607b42c9845f1a8516ae35992c68b27050434786a906261a9c0f68d9d275e216c3e786090b264a9c6a145938d521a9c0928593084216ac29985b30ca2195494545b3a45a193c91845ab814219b409281410d1e1aa418986a703da36749d7885b26f22cc40fe82af04f20a545b24593828219b435483130d4e07b46ce8d9927fa216c304881d1a86118631284608aab0cec1a88b4289b318ccac244a78dae5d7a233c1f104e507b618986a703da5d943368141024a1a3c23344878a6e14ec577446789fe1824a8e885b10b24de43ee880d2d064c2c36781fd0cc60c7ca3384aa882b18249ba857683db050409281ed0c1219b4a8e885b26f25a0c34784ff10b2203436787dd0d8e198c25581650d6a15dc1d5823f159a2174382831305ce0ca43c98c7b127e28e4387846703be158a0f6c3130d4e07b46ae8dc483db0c4c3538caf0d4e0c4c336833b031a33ea092c66d028216b418981ed094e049469886a91b3218249ee885b0f9e5b746b641ed824a050425386090cda167c18986a903da34bc6ca951d10b61f3cb6e8d68881b0cec64c42b3867631ea156c5ab27f107b6337859b024a0acc9bd8141094e1824189866d0d4e1aa40f6942310b61f3c6a1845f2cb215d415686170c964bb429991cc855b1a9c33684a7024a0acc35483132846214c33786330b36164c273937b0282182436885670a6629a41568b6525da029c2068fdb0aea3e82206c6730ce25c22156c633058a533c1fd8d432aaa097c9968bc483db129c09282b30cda0504304951d10b21a3c40683ad0fba5cac8e941258282129c304866d0b3e166c18986a70d5219bc09281ed09b218541568d871b7a18cc9bd859309ce13fca8e885d0e0a158c22e8657071a0b14976852f23190f6e2fd8446855b13641ed855483db04940a0866d0b5a0c4c0f6821ba92636fa0f6c66d0b961ad430a81d7024a050425386090da216cc2cf85b10b360c4c2b386a90d1e19cc338866f07b626c46c389af1b7a13fc19d863326f65474674821b10b6216442f87750fba20345ea936f0d960c7c0b48307023e356c25584af0c6219ac24384890aea1f8c5b592b104c2103420a81ed0bfa1be4ba286ff071e03741b082ac8fc70b14a71931687b70c4c35483db0a6e350a1edc66d0d6a050425386090b3e166c189868f0ce619bc27f84850676547442c88530fba20343f684ab0d9614dc08f831f1ad23334319937b07b65ba22e5c125062632642aac3130a9f14dc63d44d9824a19b40a085ad06261aa46cc8dbf09b22dd4654833b19ea4fe41bc8d6d0a9e2c5226cc3130cda05042d68bdd04c20c4c33681410b5a2f740928dbf094e18242e58d6c87b7254498b41258cda0504189859f024a1aa46ca83db031a331419d8ca487b72c4c2a28d68824b166c353866f024a164c31986f685b332a419d8cf4824b19b40a085ad06261aa416c8d99150e32a419d8cf5024a06340ec8b14824b19b40a085ad06260b643548d9919520cec67a84a7150e274c20c8671024a)) (q (ReplayFast.packedGroup 6 0x327c4e78caf0ade3294656859f139a144c2d9c5b30d77327c2aa85f50d12178c33986ba93c34dfc5fa45b38b66327a4e6c56f02de329464f859f139e32bc2d989cc939f05bc2aa86890bc615bc2b9867302421bd45a18f3f0b7e3c5c1c18385139a1bbc4e78f0b1d9e3a2c109830b04f6021c75c8e0529e656da35dc29706122d0c85c8bf48cdb19b473641ed808215cc2b88097021e00ca0d7cbd904022c8a0b7c1af03da1aec77485550d1219cc4f08e5502de0c2c622c1d1286d05be0b78b8493c31554769856f0ae60c6c4f0416f8ade15cc0b789e184623a9a0b7c5551da60b9c2b9831b1caa31144f0808302de0854b114c4585ce1554769856f0ae615c408696232b92085478580870afe0f7477949e183a2054235dc6bb035e273c4f049e593ca0d641a58cfa93cb2a341a68a4493c32f8c5c28359141d27769718cfb13ca313a4e6c5551399273e2aa856f0ae6048437a82170b7e3cfc4e6cf17070646fa35dc1af120a164e35d8a0f0b260d3c59145938ae619cc2aa86890612084c041807f010e1aa4982859316462ea41ad933d27122f8c55895530dea079c2408bdd03b234b24dece511cc615fc72c46bb8ce61554344830903fa083c19c86ba8c432f8c5d48353141d0ce6090856f055e0b145ec8be317ba4fc43048621067119b6ad48e6686735ab4b4141ed835e15bc5ed41af835e15bc2b9823103da0ce410f8ea907060e14733866d19e233ec9c18cf88cdb3a9c7508379137a19b46f6827b03462822336cea70aaa3a8c34485730ce619b44e6830b042e2cdc13b8e8c939b2a14036858a937b17d475385551d46178c14d866d137a06847189437150a394402888b70366383a4dec5550ce62894a0588a1150919b617395e52c410ce60f681af0ade15cc11885550bea178c2b889cf1b92272c6628dd5102e0ce4336838506f22c4c54193fd10b21e1c4de829705361aec0fe8091041e15ec0198c45022a0b3c1ac95ad1caa0c6c75349bd8ade2dcc1ad81d91ce119b62b78dc90bea1a242b992f7280631145b982170cd9205e2fa868928210ce60f6856f1baa15bc6e485550bea1a242f186732e664ff40fe885b052e0c249bc8b73289a31120f6c56f0ae608c409086f51e7e16fc75b8f17043e0e0c5b997571ba106be2aa86890ade19cc0f68339035e048437a8b73139a37442df830905624c14767433983da099416b938b102e1e6c1a041af85ae15bc6e48dd5137a06bc19c49cd8ade37245b9932d188926f62b78353150507b62b785730462155479f8dd70dea07b47518ea9048e0e0c1c28ea11cce3a9c0748169139a26f44ee8dcd13c2376c2d08ec0937b167c2d489bd13823b046e749cd9bae15bc4e489cd1b92374c6ea85b11d830d4497441ed84ca0b5c2b7821f27d237246ea86930c1207b46b44555a79a0e04a0793fb0aaa0d8c7608ea88aab15542b78bdb17b2507e2cf8be0a7f7155434485f507020d1c2b78cf1198a167c67c4ec1a81e1a242fa8381068e15bc9fd94051dd2155479f83810ade0e242fa8689068e4feca0794051d820a8c70c821f26ea178c37a8dd506a22dccb03829aa81f15542b78c9f194a167c656540586c64dd29fdc5550ade2f6c5ec859f27d14dd6662821f175115561c08389279a0e2c2aa856f1d6e3c2c7678e8b1e2e4e041508b9d12020c747318115264202449ba8a0e9b3b4cc450445038a0636729f8c56f17b62f742ce8bd8a7d3374c656821f17c14f669ec8e7a9e7f375c2b789af1e7e37429efc3eb07d23d0a9eec5712b854f66733857f1d1515ee30486990af64ff29ebc3f107ee3c7a9e6c56f0ae656529e0c56f0ae20f729dfce9b094a38ba9c4c5730ce65a229c0c941139e087c4825375834638129b6c5751d353f1e7e38e8aa67b06140c493209b7b372c6de8c48a5df52546014fa1995e2fd41a68c5c8aab15bc12d859b0bea1a242df85c51b1a4b0c042840b066a1bd41c58381068e4dd499e8fa126da155497781fd2e6637346c9cd931b1d15565bc8b530aaa2d9299ec6f50d0e15bc33984c906024bbc99e5375a6623e829b6c56f1b9e37546578ddb17c611846ce534b98d6344c69a833b19754cf65bd8b7916da2dcc591938316854cce9988b7b14120d4c5a95331a66233ec1ad8a44a6630d441a78a8ca65b5134ba49536a657102c98ec259107d4c162b996cca5fb39a413b8e70a5c74b8c9b652ef8bea178c1628296a5c70d5c1a88c02a58f020423980b8a58715bc12d94fc9df337d477684271df14ac66f48e6904f23992956c29b04254a6e205883e8457092c11551bf8bc617d414b91bf1d9d49be040807f107d49467658e9d04f2380a8e9c3a3099146fe339868906123b9474f8f0b05d609dc59b517f88760f0289fc56f0ae213841ef50c5897e376285cc35726fd3f1eaec8e649f43587473846218c4e18845ed4e39849e08aa6ebc56f1bad376620187c69baf375c2d6859d1ba5375e2b7969b1b9934b67458d2d1cd136f61008b749b773a742ba8f209b6f17cc34385e30ae219cc2008403089a131c1e24db5801e53ea6d9c1151c7136a617682ef237d3686a038d97880e11fa6cad44f1b313636204883e9aeb149420c8615088e113c23a858a9ad7313461f859f188935a65458a7d0b3e2a0a6b1c1252e4a51026b0cd991b3616b46c74d5f81c6058c0cf81e09abb) (q (ReplayFast.packedGroup 6 0x1d341558e9902160b9c084410b857a3b5c08f85131d86090c0b280390ade15cc2b895c9042a3c9404394e51395042615e8ed7023e15946f082ab1d32144c76182430e9a1e443a5872b02ca00e4094812f065e0ca400481070216042435a86950e1a395c41c85010b66211436342ab8e9a1e443a587550e56059401c823f05de52bc094832f0652002400a810b02121ad434a870d0406081c389860d10120aaa15ec56f0aaa0af4761838b1cee058c40383e90e9a0df49608f2487d303a40f08381037a3c321bec2bd1d8609141c58e7701d2058c3af803907d21c3215ec2bd06fa201e2aa819f1bf61e36a528f20857b0af439585730f1a37ec01f809128fe3a6477682f1070e39dc0b18129020a041c99080531cad1e3615e9359100e1e3470d808d015209d49828e9904fa3bb23c6c78d057a1cac0288097070e39dc0b18129020a041c9908e5702a301dc0e78150900f038c1be475f809a1d7a3c6c2e72b623a641788eec8ebf4f3475545558aaa3b0c9e68eab0072013415e8755044e08dc1c58e7702c63c6c3af878d1e1a201c1518e1b102f074c9e348079e36201c3af93c28f1b08dc02682a1100e4f0a2aac37d102e386c4708dfb011a0af43aa93cd1d56089c026875f1e364d6401c81630aaa067c74c8111046a1c3439189cd03721e324e6c45f019123862b9947f1d324f3475582bd0eaa3bb43cb82752981205e15e8755279a3aac113872b00a2238474c83871cee058c40b803f011e4c840828eed05e206840944817a79a3aac15e8755044e238474c8dfb102e3bb2470c05104ae0af42b980432b62084ca3f82e704ea37ec77681a5298a056c6d98e56902f09f43cb42279e3615cc07680e101ce3b0c70d8dfb28fe089c7768e9904ea1e5a3afc3e3102d0af69e682bc86fb0e1c73b42bd9d560af472b815b0ebe00e4026873707d21c241b2810702b6051c18e8f0d06fa238476143e98ade15c41f1881707d23c941f589cb87ba3c621f4c25b1b190e7e1f1867b0d121a042b786731e3e0fa4ae7839e902f15bc40b42bd857a3c344e5837d1d85272e15e8f0d1396238607488e093973aac11b82bd1e1a3aac02680390ade272c38483e30b6658cc79249cb82c623861bf8e76902f58cc420478d86fa3c3215eceab057a0a841c48ec2857b3aac3bc83891d8608dc3c68f1b01da0af4403c56f0c6e18e42df8f248f1b3aac1c48ec3046e013401c856f25823c942d988070e1203a43c6480782c61e361c58e768ec7073c06a475f846e08ec761846f1e490d96267856f0ae2134c26b8f1f2f0a3c62110c04d04761c22002ce3d04563aac344856f0ce60c7c0028513043e3a6418682ef1439001600281690f4500161108e57000a1e8a110c0530442010408693210ec61d7ca1b81d106ca1e3470d80dd0f470e3473b478d811e07346fd80e31ced0d96a1b81b100a601040869321011608e40f68f0d009a386c1b288e128511d8e110831b062e395c6228f0c8ebf15bc1f1932f07c6210408086bb8caa11fa110c31f0a26088418b83831e1918862cf8f248b670f8c9eb83eb0b2744fc78c45138d1219cc1858f32844338f40b282391d3207a417782210ebe1e34194446f8ade144a113c08f2b1d0016113831b04720ca40028e9905d63bb2113c31b0f1a1cd43af846f002a06dc0a14005863608e4026857306520cb41738f33042e572476182751e4a03a415b877b0ec611bc11380050b521c322aad3051dda09d40d180a8873f0e7c78c446f84720c6c11043658ade15ccb1482311d550ce606e80e91c2106be2cf859d135d05be2b985930672085c2d9816f0ade08c41b28e8d08de0cdc1b181af25dd0d962b985930672085c2d9816f0aaa0c5c74886210ade4e041b285b302de501410f89cb267911be2b785730462164c19c821706ca16cc0b785551d463a3418c8e5100a611bcacc933d1c620bbc48f446fa5de1e8c1008b528673164c2d9816f06c21554344856f0ae6500c11892ef08de2ea49ba8ea30632394440383391d1a0bac753446f82de16cc1b188170b260d84344940325de1aec5f1834d0f464e1c42c880d08de2f8240bc56f17b605bc2d983610d12500ca0f87a399e20d8c5ec436582de16cc40b83650f462b621b2c16f0b66205c1b2836f1751205e0b783610bea1a241a34621835e2e122c9c56f0ae608c42fa816f06c24bdc2d98621062e0c64728881700a60ce440385931d4d201e75085b302de0d842aa836306de0a9456c8e0f039a0e3a19cc1fd0d7616cc0b7856f260a0b1419c836319f633146788cf50d32201a310c56f0ae608c42aa8ea30bea05bc1b092f70b66501435d86211da5205e33985550d120c2235dc1210b6605bc2aa856f0d761bd42df8f3f2d863b9418b8eb68d7715cc09082170b6605bc2aa856f0dea16fc79f8ee5062e3adc11591be8b67155434486730b6627340908b43260a205c18486bb18ba0d245fa49cd995e16cc40b8c5d139a32a41628b43260a0d4435d49cd8b66205c2b78ca5173a18ac64f8caf0c120abc2aa86890ce6167431e882f105a1ef43819683270e07f41848fa08d77327c2aa86890ce60c244f045b38ade329464f89cd195e32b42cf86bb0b663b3c0b78eb705422e7235dd2bd0d7527362d981210dea2d0c6548f3f1d9e0ac45ce45b38ade16ccb0c8cae8b67166c2d9416f82de) (ReplayFast.packedGroup 6 0x15cc25e8214839b3c2c76785f50bc60a5c74f961104ee38140d289f4825f15bc48b812f108105560b985c302aa00140e68e2327364f747108e071c4e17ac34485e30ce60e341c58e170616195c70982ed188d07363ac8e2282e705540028173039a15c4b1584c11c45073600281550b8605cc0e68405263a38449618e130ae258ac2cd86870ce6131c71983851c3238e470782a1062e2e6c20a8b92839b4e6c7114173800a10142b883c10b8617cc2f180f10e5207349cd844d039205ca0e6c0050b861ca43a984050ae20f04b1586870ce6131c2928797282e07343a64797800a101441f475381e20144202931d0ae20f04b1585f30bea178c0bb84c1266e1134b088255052d1ca62e180f1000a1014a5940ef9cea39941158e67020a023c0778e2b0bea1a243398e4d063a541c738830f068e1ca43a982f10f2e04a41a78be490f7096c97848418ade310c48b4839846e09ec151954a900f220c44c81eb10fd1e8e306835127191e36046961e8ebf1d9c39346538ade194c96247598982585a39ecf4109aa397a1e2c6870ae219cc1e283c10806131a310c5eb0bc61cf22b2c0450d0e15c4042808300de01f40bf87c707822bd43438673077a131c0bb964302690f7e2b8840122fd0556002856f0aca170c0aa80910a2a4c041ef867b02aa0fa4343856f000a024428a930109e6188402287591e5a135c72f475992e6392479b8e5f038220dc571873b03964cf43928f13197e53641b5816e82ab00142f986870bc615c433981550a4636dc3e383c1098e11340bf80ff0a021d360b7867b0d0e15bc98084f326ce4d820aac0050ade4f7498083df000a4e6c2b793010d0e19ec27481550e26351c6a487590b3a1d346a54759800a4e6c343867b0ade4c042748d4727ba15c43ac84051c66353c20ac69908291d6679d855b1e851d362b78d491a8e3534349859f082a1bd46a747138e2613442698e588e273cac26b8e5c82ab05c40aa45c3800a170c743939b2bf118862b8809108825054b3a43e980a604541f445c3a7ba3a1a2d9c17f03cd16861fc93c08b2703dc0f34565800a043c2c984c10aca17cc3438523218a3d042b793011d7e3cb422d84d126ce35122b2c10f0b2613042b7930107be15922c9c7c7010a04da2b2d0c50d0e19ec2b7930109d2043c02285e30ae615c47a08f2d09a235244b993212d320f0404384051e8a15fc2aac22d1d6514060e381e687bf115c22d8f26873f19ec343805300ae13ba1bec05128750d9632a94f4865705ecb2542bd821a4c8215dd6e1016d0aae25d852e844f193c2df4203887a53fa084c6730ddd001679080051c7a04240879645294a07b478f8dfb1c36157401b804901b639dc0bb80ff0716079cac38385071a3b5c0e382e71e1a3b0c0b68e57073e0c64ace41ed80a207b20a3c56f0ae222ca085c4071d71042678d80051c7a156cb228f1e800b00146fd81091cee3c84a52855f1e3504262b785730462051c76182bd1dae0e14786810b023e1a243398eab05420c5c1858b7c800b042400281a51dd905462b785730461051e1c68109000a39dc0d08eec82130af476b811f048608fc76185131d3100160848f1b057a3b5c0b280051cae041c08581290e5e051c3ac8226828f041c0258f1b057a3b5c0b280390ade15c4394872f0e6a1c3c1f1884107ce3c641ef84cf028e0c6c71c8eaa800b042478d82bd1dae059408f80390d1215bc339805305560d943c9872f06fa054470d80490e121d5415d8e99061a0bbc0948105002a080c10383e91bf609e47618a1d000a0cac237862087d315cc2b8803f13210aee0848f1b06fa00e415582bd1dae05940a88e1b00921c249ac83650e5e014c08f85eb0bc615cc2b880430a263b0c15d82e7025204140078033012237ec05482750d524bb479286571d5618e41518a0c85770af408f85131d86012476b8165007215cc18895c9042e3aac79282750575054602981511d32010c6d9415186ca1cbc0a88ec302123c6c1be82ab00a60af476b816500720bbc0948009002a36cc384803f0eaa37ec13c820282a3014c15e8ed702ca047c2898e9905de04a408281511b650df607680eb0f463b0a1b2c1091e361d641b2822781da089c761822b1d550d9601c81091e360aac15e8ed702ca1c3c0268eab057a3b5c1b283111d320bbc43d4365823e1a242b78673257a0c32155c3e307e60f9c2c98f1e825f16b4af3410b857a0aac76b4109857a3b5c15582bd023e1a243398109061a1e3476b810b000a2842085ce991bf617d42f18ec3053209e44fa4109821239dc3c68dfb06ca0af476b810b02ca00e42b78573025e572410b83111e4a09d475594c5009a1c2450e85a114350d96072838d1d85042615e8ed702ca047c08480e901c603747618dfb1c36144c01f80511b66387c72b8365036e3092084c2bd1dae042c08482ab85da3bb2085c56f0466091c1218f251d86194c2e14109857a3b5c0b2810903c206f478681b102161c643bd82ab07060af408f86890ce60c3474c8ed702ca3b0c1be83e92d3e37ea1f4c03904f202a4a6288bd0022531c384437d8bea178c3c6829885570af408f85730a263b0c0978217062209d443e8eab056e0a8c06a8e1a825f0af408f86890ce60c2a085c2bd1dae05943c8872d065e04a409784ff020e3c7ca738e5682130af476b8de10aca)))) (q (q (ReplayFast.packedGroup 6 0x19ec34384f2802b0df40f680ab00be005400283a30d0e1a242b98673098608940a38f411e5a1cf41e8947f057a0c247a295ed089a35da1e8c37d002a581c077437d802a529405541ed8716017a077cecb01be388a055c0ab071a017a055c05f002a5a346538e1101c23b1202fc08f002a017c1be8e7e80bf0054047805f01b215cc07080ed1c1639a405581ed28fe5854077437da94a3a1a055c03f0ae615c41be40158156005407280db1c22023c73480d90392035200ac0ab01b6023c06c85a1002a08ac1c38e4d1c16399c18e96151ce9005611585a107be0af41e88225028e023c02f806300c200142d183871d06399c9ec8e7b072613541e795630f8a0054ad545a38b42023c1c38e4c8b430f7c15e83d1044a051c047822b0b420e34736856f1d063a2c9ec86c519411686115838d0cd9089633d8687044a13ba226c005277e129427f8e4b1c5215d46d343df87be02aa1e8c0ab07a20f7e073808f1cfe03941c68ec487a3101c1e883390cf61a1c27994ec87a3101c05580e5011e036435d8e68844b0fecae740ab815637f40478de906720892088c17703cd02ae6f38005072602ac6f2810709ae0f441ef8de30382116c08843df81b203521e8c4d7000a0e4c0d881110a8605ba055cde70156023c6f483df044b37fc076838d1bdd02ae0558dff01da37bc047838d1bd102ae0f68de301be37bc15e8e051bc60f2433d86870ade116c2798d471a92167432a8d4a811f018c07180dd0156023cb028de3057a08ac7028ded067237f42bf822507a2379a1efc33909ae37f21e8c005067237f41c981ed1bca06dc26b83c5920620da112c0e3011e02acb0282bd1c0a03746f1822b1bda0ce46fe857f044a01446d94225800a15bc02189b30aea37aa047c08f2c0e0f42047c0ab0456037404782250672387400280ab057a389c2b9947f1c1a15d4707857f07123884713856f1c261b146e3422581ba023c19c8e1d000a02ac15e8e270ae651fc7068575007e03642b78407044a38241158e0f0afe26d40cc8e130636326a112c407000a037404783391c3a0e4c05582bd1c4e15cca3f8e0d0aea00fc06c805302ea06640448e130496383c2bf81e90f7658d421095b483d307a403180610ece1d6c3fd822529d60c842dc411180be018c08843398ade15c460642bd8812194a047c08f057904460888144857b036406941558eca050a088c73b0f6e0f2a055c0e901d60ce43a68ec5011e1c6c7654005800a055408880ab0e2e1d32055c1550e2a058c00282bd2736431405587292b76078400282bd2736055402283c51cbe014c6d981bb1c450f160db8154844308cc12282410b4502ae0aa8005057a4e6c862874b015656ec1ef855f1e6d02ae00282bd1bb2127438a81550e564e6c86283c5084202ac089822107d2397a110c005057a4e6c70140aba6b21cac6da80aa8223001415e939b0b423cb40aa8005057a4e6c3948e0301c6100c2f190c5078a17cc22686531e8a1c540b180390e1210841f587531c46044438c935929ca08841238eb3279a3b823a9c005057a4e6c20185e3218a0f142f98729089a194c7a28e030e2a376424e8155008a01441158db31d6656bc72f472982aa157c00282bd07be4e6c79b471787be0af49cd879702a91c5600282bd218a4e6c7244709800a0af49cd90c51c92001415e939b02aa068478245a38bea178c2b992ad1d1d15960799614857b055400282bd27ba57da15ec1550ea60af470181a31e090af63ac82bd044f15bc11340af8e2e02ba15ec7590ea615bc2b9856500fe040411682bc8acb05442d18753057b380cb0081550ea61d342b2816b0ae200143ac84010782108434386730f8e131c022856f006e0af4ae792970e521a9c3849359015604440458715021e4c8238ac0511c45168e2b287530ade08ac38a805300ae0e7c4498891110e26f40b984d50b461e9c6fe4715845600143ac84010f8e15c41e08753008a1c5470187a7845605542b2816b0ae200143ac84010782108434386730f8e131c2b7803701c60af4ae792970e521a9c3849359022207b471142bd82aa038c01b816b000a011415e808b01564d647a28eb307ee088238ac6870ae608cc3d38af5042915962b880050eb210041e084210d0e19cc3e384c70ea60554700887d0e2a1c7c2b286531d92220c71080e31c723ac41519739036206cc42048838eb2001420086870ce61f1c0f684c690ff096c99b4841a86e39722b2c6870ce600143ac84010f8e131c2b883c108421d4c700815501c621f49ac85a1006e3d0c420872929123ac42b2822090fb044443e45659c0217d42f1856f0aca582c14e8eff1d3609f450048418eb21d4c70085a11e863cac0aa8571000a10041e084210d0e19cc3e384c7108221f60f68e209083038c01b856f0ae6044438c822d046609342b294e48b431684002479781d63cda15ec05305791d66ae681548ea700140aa83df2b991d3607480e31bdd1ca69ef8f2b07ee3cba353c04f009a3ab22e1c73d1e5915960b584bd82d23b7a1e8c0eb1be105ce7a18e471e5d055600285c302aa05cc1e84415846209721e8c56501e20f420e6ca2d03d628fa0b9c5c302aa05cc00281cd27ba18820e6c38b071a19cc2fa86890bc615cc2b881cd098257ec3e395ed0536021c35341cd8d1219cc18584151c3e04bc0e68e4a882b) (ReplayFast.packedGroup 6 0x46b413d8f96882701d404d8079059609fc99a8867101a01dc19a83710d5e548c48c88d30642104a250c0ad03d609fc1b88425006a186cb6a87a9055e09ac2519523129d02b601a84a1015a186c45e40ad84fe18bc21286af00f2026c03d85c90b1e01d416585cf125e00fc02186930c0216b48d595431f72485c17580ac8b9f026c498458f813624c415796d504fe0ac445f44a180f2026c03d85c90d5e109413f80410086128c25082af05625b5446888c111761a4c2d6836b08da526417582ed2125128e357809b04fe255448c846d06962252250c6af084a09fc250894f122a11b41a5888c894301e404d807b0b921abc13f862f00821a4c30085ad2a4618f4aa1836b105e24243de81090af1109604d827f0c5e010402182f311060c1c18f84250d5e1284498892f117e1a4c30085ad0562550a250c09b04fe0dc40f5895511825d3c4a7442591060bcc13f862f11ae24d44ab87a72ed500d601a870887530bc41778fba81371bd401a84a1084a24741d4809b040226ea04dc0350dea12842128077008601e419a809b2359128601a86f50752010402189d90942247409292a10ec9128601a82e7113511b616894a8884b09fc1d482610c5e00d4441893710da256a209c69300861e5c8d185750d910ea601a803f00861bd441888d885d314840cd427f85d209fa179c0410086104cb6a42e9824a010402192a111c623a40f588fa84ff00d447e827f0dea23da13fc8df006a23f447a86d300ee01d403c807b0c46180413f88f105d2080445c861b10ee0bcc30d866d11e623d42b395530f5223b412f826b0bbe23a2179c34b0f5209ac47442e985e618dc01a88fd00ea010401f8043008a01ec174955311da0ea47ae908d084e120484743a991ea1a84176952b11f50ba631b88f5008601e403d88fb0b9216b48e0427f91be23d430086230c6e1a84020803f008601e403d82e911720a5415788fb0b9209fc35785ad2a860426175810885d323d4100827f91ea180431b86a10ace1b4c0208043008a01e403d88fb0b921abc2d6952b0af2424c8e5880909460ba202cd6fb089500d601a86370dbe1bda01ac97d0b1e128402c842511be22e447a929d0402216c9bc9295289a0ea445c88df253a216c3b687cf06ae21bc3078041007e00d40218875014e4a647ae827f0bba048c122842d08da4f0a212c4a10b1e109446888bb0f8e4e1c4299291266a22fa212c58f084a245494e885325224cd4497442580ee01d403c807b19ce098431780590da601dc03a807900f64e1c2e7885b26f218b40538425252a21e2316d38710a64a4499a885b0eda0164130860f050a0804483458f8942220c316858f117118b625080591106183c317862d11a2253c13083510e7918b644187a30d32495c316835b110118b634c9257270e214c94893351245128601f804310610bce35788fa80b3128401f804300b20bcc466862d11da242c462871706d61c5238bc9650c1223b401f80432a421c5641489428c5b18b446588c90e2a2102316c62d0e2e1c543cc836b0ff600fc02188288e2f00fc02188f106d620a44a4462d8c5a182438b462d8c5a2444486854d12261c5629294468c5b1a7438a93ed0c591c563578714919b0bcc02c89671232234c30e89b70c12233447b83711261233647b952112aa22f613587a885e701643d182f29083153446647a3807e010c4188841117d0bce02c884112610166250805905e623dc4db869924ae220c4aa479991de1534479473d86d61e62179c2f311061cf42c7c8f511d2238c34c858e8e7b184413a862f04c21cf43d187fb271e22ce1a887988ff725142a6894a8f4701146ba473d92ca1e8c4a142f391e2264c34c888324ae252202cc4a10ff61cf438a8059253a0b3c190835710b2214c3c3929105e64cd410088f48e2b265c38a896880b3244402c890a8e7b1a4434e891a894312843fd462dae424c4c31688ee8943128447b89af03d64cd44aa886711061e1c48c934f1129128635c86d30e7a23ec0f588e911f61a6c03b803f0086011403c88291172220c19a88df253a0d5c1908859094250b2441c041008621f609292a08e7b21f499a88650e061cf434d9439108121f699a88650f360dc435c944b10ca1c0c94e803f008621f44ab882911ad21f6433880d0d360c846514841824a010401f8043108207ac95088c110622552420c03f008626bc41888d68b1f1ae42c747fb8a86249a250c78706420b3c25082f5094a3b523e3c35910e51f161aa88968f4f0d3c44b4797807e010c02291b11f7a09e4900476592b607ac49b475989921234298475386420b3c179474d80964ef239ec54312191ca610097328e2f150c4bb471580ea00fc022807b130615344d6852508324f9422447098a86261a02cd3b700b11aee85a82f1247919b62468041008a1a9429384ca8ca744dc17891628b731a2c26545a3a31a46722c0c169216102b613e88ba813724dc48e832113b10176349858080b70f742794059923e14e4489400d81ca09e404d875d0eae1ebc38c9635002602b2005c3f9180d002602c800d00160024003805b05e2069402e954c8b4303d41fd950f07b9113615182b687bf01fc04195d1016d0f46a3a81252c7d07b60f68a3c86fb0a2c9fa41ed8a862912084c2ef218102ae29b8a3c80bf178c084401580be005405596490672)) (q (ReplayFast.packedGroup 6 0x31ac69a8d891a5e518c2a08d1a92bb25743f58c0f107b063c41e495daaa6149c60787e505b60e04184495b86aa108413a913928e259823abc6190c361d5ca7f86ed24bd1d5e3768fcc8b33149ca6f44cd810a5032263d78f098d031eaed96510c861662000c2770001004606f877b0eee1d5c38f84cd0022031a4abd2ef06ce0dc45bf400181be08f415282b7000257824aac25704a60a524a7c30905ba08a21dfc43b077d04b607d828d2c5a04b2391c03701ca1c3a0aac03902c603a437f400f846e53c439180c7001e00440aa451182f612fc288494b84a20c224a4c3fb25d5251eb1680ba928b1024240458d8b1a4af24a1c1e503c6022249ec2b12d4924de36a9704926b105c1d04931805e00c41d08491026d24be01b803d1fba3ef43628fd88e8b00dc01d803d007242447ae844121190bde34e82f68cbf3f7c7d5857f1fc9197601b803d0cbd12b6048819288f7100423d41ad806e00e432e84ad0359197e235842a895b1d1424287dd0959197632f865d006e00e40d695cb0e81249e4e4854312f100d601a8d58924700d499e491f806a2bfa42bc03510ad030601a80c0923b00d4647491b806a27c248cc0352e29245e01a971e922b00d49554913806a5a02488c0352de1243601a96a0921700d49d44909806a4aea0ccc0350331241e01a92ae920700d4ad94901806a549a47ec03527ed20ce01a883291f700d4a2d4495806a125247bc035268123d601a93a491e700d49bb48f1806a4c62477c0352691214601a885091db00d499448e9806a4c9a248c0350921238e01a932091c300d496c48df806a4b2a019c0350065022601a808891b71b7436d819691b300d430b952691af09ec97448d384f609dc7a648d184f609dc7ce48cd968e2d741a989fc91970a6c136826b032523264d4837106d63162462c6872f160012370c6090d264ff456986e0918300d420393448287057c0a148bf810e10ec1e3468f86b21a3a3b4c6270ed103260bf80c8917b0b6c6b148bb8d162e2245cc60b2e011e6604e879887a31a0c1e8450182e21402094c15b025122de16d8308801309f4004489b8c46364244bc0db2e710ede30a83b6912b0494a05488d824a4aca187c125061d0c2e092830a8d5704943554883858a59e2211c5dd0845220609293d490f30494b4447698c0e1da2332c6970cc921de34e950c90eb179cb9446bd8daa1af2439c6972a7921be349952a90cf1a5cb2e4841807a58da41ec1252a5d20a601a840b04b24d5a094c107025120260928310802707040ad810709ae004caf747fb86b60d5c51247e38fc64eba3f9c6a328e51f1e037805700a601cc33786750d4a5dc23d4c7a90f8b22dc2a2898c889b08dc9e5844c8f6f257449c81eb13b51ea62a1854711511e9e0f589468f4705ac0b486ca8f3300d413792ba8f2f0454aad80d4861b049418647258a8614dc58343cb806a596a064c8050a2d004e39287b70192004c1e5476587260f941d9473d8dba0b6cab745c7810201fc2e347178d221a6c6c14365880e0d9238ac3ed07ea49f2259c039006e3d6a1e8c17b09660f42196c32d0e13521c0a44707854a0a8c8fa46bba08a40dc150905e8d6f0b3c19082f28cdb00ac017819a86130494184462da76e066a2c3c6430b0e16fa301c12505be0c3a257c161028912a66268cf9024a5dd2250c4af0cba12a2084c61b00f70a5414d807983e2085203bc381280501d680a914305464542022c03500a64dca021c31914fd010637a8d98807f00f421383ed27b500d601a893d0086042401f8351008900fe0228043008204241a9803f10e50116021807502124e1c42992a91aaa1282021c603006a257a020c0450082010c1834075806a01dc03a807900f64d32301c8830089173e80982a7228110967f69095054e428a141c261069e0a0c3838d548213042401a89e688274094151914e80b3411c90f82a723b500fe01f804307120a52022c413084a042401a807500f6279c4e9898b0d3a180c23f8465008a25b49d7885b103a173c3f94045821200d44f386031202189c01f8043008a4c2442d881d0c7e0abc15888db0c3a01622efc5fb0895173e4ef80350b5a26fa2c7d04b0546477a251c1b9037e436a250c0351201109601a89df007e010c41880350826236c084803513ce0d5c03b8075008601e403d893d066a0c848d682012699104e01a891e828318040a042a984ca0aa2179c6a1288909fe09384ff21a5042601a89bf13be1a4c37a89d30b5a1804480862700f201ec2e4804104fe247c17988db2daa0abc1c4863d105e1ef42bc81090d750bce03a804300f209d41588201059646aa13fc035137e277c34986f513a616b430089010c4e010402182f3060e236c18f893d05621ad4aa140ad8daa177a04dc2d7262100d601a8413015a109448d861b0f5209ac4ab809b0696225a04dc27f006a104c056861b0f5209ac4ab836b1372026c4d786010be2097cb6a82af084a246c317846d107a1ab435b879f2862271a209c0ad11ae09fc04d8413015a0ac44d74413884a02b448d80ad11ae026c05689b900ea01e4165804304021f148d240ad884a026c13f807700ea00fc0218079015a0cd425082cb082626dc468891505620c848fe91a304fa3eb2209c09b04fe1a4c20984a30562597445d44a380f201dc19a803f0086246446982010642) (q (ReplayFast.packedGroup 6 0x1d0e02080d70d9751ec61b46a18d6a121c1bc958927f21a84351d55310f11a8616d8d3116ae181c351465d88be35b2243c4870dea197406b80411b86348c61b8dbf0d6a0b6c3028bd50d96537c6dc86a116d51b2e02080d7186e2f5437a8dbf0c0a11ac16d8b070db21bb4365930f07060e041c28895021e29d40ca81d9012217fc5b582b1014e3e12365cb0702de1b2c2fd92f70702527c44a810f03291b2e5ea862706de05bc96d8b6b056218fc415877328ae356a351cd2b1a622ebc5ab86a18b5a15e4417893c8ccb1a54651465d8cba199429b8aee8ccb14ec32e45798d261ef440685790d9207f418f83088cbb554c0208dc31b0e1ad427f86f51b7e52d46dc4641993214ec56a463d88d61194683460b935e11ac69a45ff84d64a8a2eacca908d631aa2dbcb7508d62d5a2acc41105e9146e83c81a31ecd12a683881a31ebd127e19086b50d950e9e0d28f86834f1814235864081af035c0208d531b71035e06b804114f1035e06b81a7074e1bd465443a7874e07f451c86a10c0216b42bc88110f7a1f84417849f190a554c6358b9d08d6189c31d449f808232643508485024e12a21d3ca39008232643508883264610a465482af190a18042d68b9d090a049c31384ff095618f440e87de834f1a842b380d705ce069c36a83a703fa220c214849f1b32365424288730fb212a627f84aa8853186c1358428893f4c8c157861b04d60a74020816f0db2127c33b86ef2c0614b430f8444893f4c8c1c19402874f1ad4190886f01ae0e9c0d34429aaa65aba1d3c6f52925069e35a8321034e07f402086f50851069e0208883264636fc157971117a9035e02083a7034e36e46e18a7506aa035c37a8dbe885321bc6df41a7874e153c16781a71b9a0c8435a8a7d06aa127c21486f51b95127e53e82e71b1e049c3c18e372b7e3b42214d5531a5611ac1408bd8834f153c36a83a70ace069caa986f5085234d454589af08220d54053876917c110a635a8321040221bc6988a8706aa1adc3c487cf08474cec6b641a78d42159c2a786d5034e121453b84ff06421ad4ab543c78fa210a20d3c3a70402153c6cd83210d6a1bd40d343a796f22d0c5b683a70dea2dd21d3d5831096207460b8b5e85eb181c36a82610c4e0ac431f882d0fde4b2441040d78b5a5134409878b0d6e3262020c88f01ae1bd402082e705ea09ac30d818d15021bbc33b940300ee0e141c19323254607f418894ad074e29f45438a8b14720c8435a886e874f0e9c0938ff72106429c84e81d905462ac21d3cd9b190a2bec5e2832103b201d217ac6f500820bd45348d8f1b322d946cd83550cca0c8464242f581ae1bd402082f505ce28245ba8b6d16f2049c2d6818d15022a5c13f90d503b20c140bf908285eb0b9c540977b14fa2a1c5458a0b0c1a5a720d3c86f1b31035e29381a70a52010437a8d9b190a0c840c68afb190a2f141b78a6903b2344c6cc846b01ae0e041c2847722cd035e5e28afb1a26366423581911a86035c23b945e8503098449f41a78a52069c69580410a4e0a0417a8cad024e14a417386f5135e11ac540818d162e07645f0836f074e11dc86143a7870a11dc83f42f58502069c27f80410a361bd464f8dcb0d6a0c8416781270d46181423586cb1096211442687cf103a1f6c3c287050cba1fcc25082f50ac60e9c0d181d903be077424f92a70ab216dc3fc89c10e190a0653e81a78a52069c52986f5150e4ec454541a78a52069c6358d350d6a13fc14086f51a610a06aa08d06834f010409385290a4e0b9c19b83ad031a2a0437a895f03b2259c4d7846b08ee432c83f8805078d01062ff895d084611ac30281a7185206345e2883d14d2189c02081fd05022d92211c6f5066e2a820d3c5ff12ba11ac30281a7189a06345f08a8b107a189c02081fd16f20a06053826105621dc414041a792ba4ec453e81a7031a01020d3c95d08d613fc0d38b370846158c0ec818d157d108e40187cf2676307a0d3c95d0bfe4ec423584ff0dea063441e81fd12ca029c0d388030ac6076458741a78c0a1f3c3b6881d085a17542118bd8808309ac4a2895d0bfe1bd44af81d9008230fc6c78dcb1b9a0b6c97b846b09fe01dc1c18563112a4a8c3ff811f01421d0c0d340418dda17fc37a895d0842182c2548c29133a01046b08d9b107a0ab423581fd0c3e54b459844a98bfe07644ae86f5066e12a44b3d3b1154112a61358337189a12a416d92f703fa01dc1c1869f112a4a8c408811f01421d1c0d349458bfe1bd44ae894512ca537c6148c49187e4ec4626496596ca2db45ba93b116f125162ff895d0dea257c0ec842104ea029c4a2965f1f25257e5878afb162e4ec458a4945884251c44028385078e1f947ed8c29075a30fa2ffc95d0842258c37a85272aa217fc0c6965f12be289459b8c49187e313455f80a708d616b40ec8fe51fc63e4c07f894492bf0b6c3f28381070a0e0c44a8309286e07f4976895f14122a2c53e8a0f150e16b431382b12d5a2cc24afc95f03b22ac454b80a71f6e0ac458a495fa2d643ac7c9914d0636029c5a1495d82de25744af848d12c61bd4aa985272aa22d5c6988c0f0fca17fc0c6888d1a564bb41c083850706294c5708baf0d5a34d4635889503b2189c15886930b5a550ca1b91410636436a4afc7eb181e344c092818d05b61bd45708baf1a62) (ReplayFast.packedGroup 6 0xa7c7408a5b0db621bc6d284e11cfa114c6ad486f82e20a7c7408e8914b61b6c36c852f096e39e42988421093a150c29ad5eb1cfa13849b242ab8a7e14d453a429f8abe29dc2ae8f350db61b6429784b71e3a14c42fb85e50896108424e82ab0dba065c04881b1033600b408281151cb621bc76e8a6b053e068477d429f8096058c01c951302260a7c794872f13ce0c6c3878eaf07e258c479e486f8bda179436c838903021bdc32b8efb0816068457142ab8db61b642ae855f14ee3cd41558e448c5721bc3154ae38a2e1464267849d156720dca358112953305d428b4a778abe3ce2535c6d90486091c7638f3d0ca21bda0b8d36502e229dc2678a6b0db61b6478394911e02138477a84530a6214bc210849d096e57ac77741718db21bdc3428ab30d0619e45d28171071a2a641c5830b0bf217b42f286dd0db2195c571960d04aa0a5c4ee86db0dba2b4a571c68506161b6c2fc85e50dba1b6414d89dd15a714e42a18ac38aa2355a559ca77071a50dc54c81710d0619e45d2838b0d0a17b42f286d903ca5664044830904aa2a7a54cc5ed0bca1b6454c8a9f8cae1bda1c3c387061251fc14780292cdd2a66341867908160ffc2744a77953219e434184f309da0ff40b886db0bf217dc2f685e50db20e3453b852f0a62030425b844b0dee195c2de8bb907ba00ac4234a998cf21a0c27984ed07fa05c42678a6b071a0e141c58a99153e12fc28c4a9f9cc23b8c78a8ecd1e46012c0af824303860c6407680c319d52a66341867909da0e3427983fd02e22e942fb85ed0bca19c436c86f70a32195c26593010b7a0224abf800a94ef1b6c2fb85e50db214bc29884b7283505c6341867902e205fc27643158a760c52535c6db0dba1b6453b85370a8633a46e28a6b14e929de36d86dd14ee14e46388cc106ce0e147874a778dba333436c8d7314c229ae1a98efa94cb178c2f9844a94b7156c74242ff824a0bfc3464a3f851e5b3a518c04d00924042516ca2d1462091411b91e4946328b48e8823b241128b611c82470486476a508c1ef25fd283e17682f1235d1d96a778764941b05d406049f1848e5c0a4f3c0d9017210f418d80dd01d603a4b03904125fe40ca021c15b0632010ca43832893c3277c5618371153d277e1ba8a3093b726bc23584651a0913be35f84ee93b3062401949d388ca11ac68049cfab120de4b3349cb8a7201024e4ca6514e9003e151800e8027116c00949c78a9640f47a8827d204d1dc686690cb0ee2426a4c3c45b130d27060f58a86937f14dc52e49bd8a7229aa4ddd44314e926e61dd8032935326a45138a0b06e229124dbc9a913670b6c0f649ad91d2112a4d4c9a906ce0d8c50749a99472265e2a18a2a8cd7066c335803285fb0bf496943cb82fa03fc1e548b384c622ca368d2a925220b5c1b386d0932750d499a49918916142c264498b821e51a201ac0510069261e06d8012930707c4108497d82ce05ac0b6907492f300e4aff4977888252f24b6c0fb0802534a4b5c4092965234e9b7824f129d1d0e04197768d97234c2fe422d8d961d0a0fbc1f7045925a6b2f810292cf407c8a482a322b525960b2816920c9131e0428135098d257e4af85390a7e2d9a4afcb6b0a6a2da23a1c74316a525760f18182928b03cc044493f8b56066a49ec36b1719234e0fc8273004e0b92468c055049e02220f9c1f3042d21ce143868d27de066a408c8d1102121be29c853f185518ae61b85351859026e5fd8b2f18122fb45c0809b18650a0e15882828a37146c7c5916f034a41e228dc62b0342146a427c46b08be296a426c371141520f65fe836717dd20ee13e88238aea1562410c95717c90b2e04080870595204e65a846b08ca32c2408d1bb04f23f22401c2791f95152e469902904f23d4a056c34f015915262a485470a9515262a4853f0a722bf23fcc7f916fa0dd455947f986e20dcc54c4743963a0dc459c46cb8d961d0a3f9c03d007600dc7cd47ef8fb231741ba8ac08fc32ea454e8373170d1f7e1b3883a8fb30dac1b1836915a91db63a3876c8f9315142a08d508f171e143c4caef0a7a2c0a3c2c54710451e0e9b393628ee7150c29c854715c91dc61f2844c8037006cb21819a8edb029c309972c815b098c30980ac8ed3315c9c58ba28e872d0c1b18b228d970dac1b38b1a864b1a741a683248d470d2c23646a1a37248cc17790b68c8314840ca462b92d642da2eac2dd042515665b6854316b1121e0fc85fc8847107442b42f58d1a130c1d1800481af0d545a9404185ea1d0c37a80d700821b6464c8ca9173a3214aa98c6b0baa32b4302862705b605bc29a8c8d28aa1cf43568ca50b4a18ec4178579193d0bd624e82f506f2035c020864085eb1d0c16d9589280621e206bc0d700821b2c24386a10ab210841bc80410dea1f9497b93f90a5a097c17a8dbf17ba2a1c5ba84231ba21cf4305c5351b55108e30984110daa15a431587110fa2108a17ac25f0c0a0bd45ea8b2314161b54208846b0a6a029c5e596f90e7a1f244278bda85eb181412f862705ea2dac29a86d508222da439e8b730ad24a4cbad42f58c4e181415882f514ea11ac31f882d0f964c7a17ac41108d60bd22acc42106f2010435186f527f22de46e1860b135e15645f046a381ae3132350c0d70d423134350848706f256249fc86a31a691a863a186f50d41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27166cf853f287926f652389c4855726f41558a6e937b0aac4de4e2982d2057488b401180220ada713c27704f63e02710d36f04620b741844e1d821e560416d819a85cb590417281f9052d386ea608b869c3342fc85982eb21212a7654e87df1535385e30086070ab1384e2ea82189a5300a40fa8846938b27146944e11821e066a707d5dd2a21371e9188dc71f6d38367c2913522ae454c41d91609c1703fc6cb48f391e6563a6f2cda9008524e66f296d68b3b16742ac4013a30e004a3e1c7c31271382670496bd2d893826b5f81a3034206ec7a34013a2b2404c839801321b5371e90a91a9107648926a4cdc71a91381e485830e9bff039c07680e11ea137f60c48dfb85c200ca6e3cdc7213e0bac84347c381d21f0a58ac61d053529de58a8a769be30c6c18e91fe9b9f48b46e780df20c537be06f800e9bc300f401d91c69b9f3784916470784861d3a35dc7070d76373c90e4ded836a06e48004de7a1d606fc8114dd1a42a37448af4d8f9bce363c7b081a32141379e8a98f85034a41ca6f2c1bb036e403a6f1d67f26493786896924d23f6418c6dac15f1b69363e0cf81a11f5d177e2f485de9637363c58d4c079446284c1a889f48947128c6034dd98bc617cc2234dd78bc617cc22745d58baa0c2a4dcc8e9137235122eac5d5060d374e8cb925f03463f8a6e8c1a31f6d373e15391d89b97242c1854dc79a920bc417691a29b6f56240194db58636003a6d9c17b297d21be025886e861b0b74186470d945a305c3864c4787e24922614cc29188e468c12092089b574b6cb6f4d95a0fe06947c74d91a0e641f483a907b048621026c7cf711f9e067c8604d8d8342068c7b54945810e53da12cc259128902be05792f88e0f1c1c35d4d7785420a94808429d8bc617d414e4d758bc617d414d4d63a33a3f940d192648837106c06945098a1202e26b0d19d24ca068486a4d5b8bce50826acc5e12e852e1e6ac8b8721053566b6581a303423dba5c3d5611f252c6e8bd9085034a3e52523c5ad0b4a3492367cb1b170d1b3631b884f08ca291a32cc6cd0cb21b3a6a9d65503a935460f8821692ff1804349945312fd163e2c791fe9a9346948fe82ef21412d665ac91068e7f1cfc8814c39a21a48cc18e91dc8527119449441db8526076a3b8c7711fe9261e85d925b24c244748288fc907d6261a2ebc6370bae16b461c4d4796ee0d345a74d45806612441d04d2f87e20fac93c4ceb8abe194e329906f20ea0bac83b4ce799d6339c85d82ef237534b60ba96549a03407c22d919099d7339c17682eb211d339e8d990af05e248da660c04f009a01248184ca1807200f401b8f68987f0854a658c3e96d33e2c41d917c8b5f2da465045a78b4e16bc94283e5250121be027886e996b0f9c1f6912a970f2e1c832815f20e9222e232888a96e316b45b84ca9846608bc5164ca7a2ca458c8b6913710763e1a614cc471851328e026804b21b12da60748b6899432da407680e51f1d301e8aa81c321b50676015819c971b3f1c958855895ff001414a8def1d7a3b3c41d8e8e8e2b2e3457f45b584a60cd22d7c3e70e29169e2d785b50b4e371a5eecbdd180d231633988c49937326c9209125063647c264dcc9b22260c5c87e4c9b86320c748f04c8f86320c748f145b98cee16e258ecb1d203d315e01c803d21950f6e2f483da9813012c6044c178096305a58ac0e9162929de53b8b149637058c58d4b8d83762e3253bc0ed14ed311e122823d048630dc8db4b7d98562df2621cc43244e0f949144c4387e20fac9104c29986e30a20f9c1f3042e30fe2b9868c986f0c445164c2b87da0fd49134c29847e091c8d54c2584ee15621dac03b0aea0fc41da4c17809e013487d4c09809a01247fd4c07a36a09049274bdd847e091c8e74b8980962e22125c055049602225edcbdb21de0bc488646538ca60bb4177913897b70bb417790f0975f012480644a389462e360db8ffc971301247fc4395848e0e522c0c97d0b012e1e0b2816302b643725c0c3ed07652516028894496ff08e48a04b7da45e0fc49114b738fbe2e725b6c20f06620c1a5b4cb6901c603ac7d94b699f0a039c8ad49399272404c06d8f8496cf2d9c5b480e701c23d2a5b4cf8f01b6407a5b3c0e301d603747ab4b59a4060c6490c4b1d8382439a58dc16902ba419a58ad48f291a410257fd0130382436a251c4a30366441249cc0e301ba3d4247fc8ff127215f44f54afda12a0a9c7f64af585ba0b7c485890d074125960af896495cb50fc15b4a7781be407a1fcc05707f20222535cf7b04f644720fbc1f7257a0c3a0f0c16303c1296e9458561251916762d6859d16e1279e13c855890df0124803482384f2208a3e1c0df01ca3d2a3c7c03d065e1e3c3c987b5299a1c3a1cac3f70729001e9ac8007015114d615082a51fd50a7e07d848082e31b6436d8171053e3a0452d8e890a5e14c424e84bb096e10847168e7907da14d4727886f13ce14ec29b87c293cf21bc0b8829f1d023a2452d86db0db214bc25d8e2d0a6a393c25b8e7907da14c4210849d13ce151c2a187c3906e57ac39d8e7d0f86015c1fe93650db2143437b863711de11c40768e6a93cf1b6c36e86d914ea33a46e283531ce514d629a886f899e4d9229ac171053e3a047448a5b0db61b6429784b71cf214c4210849d10de14dc29a486f82e2) (ReplayFast.packedGroup 6 0x7ac62f4f698d5e5c826bdc33b173934661688f68856735c41598d4297172eec5db81eb171531f663e8d7a98c334640f58c609ed70d9c35c8f6a979b2f346b74c7583d631d27b5c2d706a610be3689509085d3da609397529ecf0d641a98bf69ecb0d641a98bfa91fb4bdc47e888c8fab1f5431d4f618c3a076c22543bb8776177a7afc18d0f053d6e2d6944c8853554c1bc842900fe0b04a5e85fe8bb70de49fc44478dae176a17ac67b05e910d6acc84c8812b02fc05b8ed7088a10d430a8095088d3d5e31986c09ea71a44ab294648853500c21493f929952b961218ae49e9f03e4aa994bc9e9b24749da85fb03f53d1e29a819f1c593d0e9db94bc9b6b037c6da4f3f8316061c48e84b70cd525364a6920a9e7b431c0d28fd69e731b6c2f385ef08325ad2268c4d309a2439279acd3909fe353241cc08d107119ce339868723a60012532c00507462992594cb2924150bfe6ba82ff05293cce01c80371ec90bd633986890d0e0bd26a0cd4109fa34e2594cfc524664a9485b8b29237134463449305061d34266888d0887533d941d48f989e53335c27e8cce9a13342427f8d1893cf434492682ed24bd067644a819d1b9525364a691b913ce3f1246bc24311ad3c9e0f896cc873710041cd4f258bce17bc32b4f23a4e6470c9298fd11076499a790c40511a13c7e92a827b1fa91fbe1b787ee9e3b0a8411b95b89e3710f40b884449e333564a674f158bd217c432b4a3f947e0a3c01495049a2313f427b8d109e1f013c024901c82870c640a143c387863c367a0855d1d0d3846135976c9bcf024470848818b5a22026e0cdc11bce5c5a780c64d071d25561c7895506693bee0b08efa9daf03ec76b94fe9df705b486e4ef5807a00ec89e4cb999724574810916921d236d48a54ec782d2057488a48039d8e46f440192129de70a9415090349ddb26dc1854ed7a7ea10fa1e1c3c30f0536ae6ac8daa815f038c0574bfd858a185c418829b12aa09a410a4a079486288c1a48a06969b0214776484f8d9a213a501c08506690f0e1e18e9a93db280c5a6835517f90b6616c89ae87870f0c76b87eb08ed07360e68a6c88eb282c4f684749ddf2a343fd8a089ddb01f423f4edf8696332a4f2c9e518060d4c6274edd81f652f276bc3c30ded3b5604093d29da718f432e4a5b94b64672767cfc11efa0c6c7d44ec79d8e3ed413e91a69d9348e48f5831b223d3b1e13d82771f3d32e665c80e901ba410a65cd15d01be40825b9cfd324d249dc41d91c48fc32dcc3f04c8d99c235f4646833b1b5d197e01b865f124d0e560b683948937057c874447593e60dbc51c43c3878606343c543c387863a6a0fcc46704e607e418443c39d8e32e423984750c2a106436d967f0a4619146cc849b293e00cc134858b07864e12763ccb91d2252fc36d864b0c8a527c7638b87147a150c7464a558a862952763d2c72b693b1620083fb07413b0e10583089d8317f4b1684668a07140c6ed4cb9a76e32e275ec35b164d34ce1a88e4e99733af474d4a1386a20d5c5094bbf99722efc6994af994862be45444ebd891a59fc74895c114993ac693a92710ac2460a5d1c1eb19892e4e5ec8b93174607ac5eb4eafaa76570432b4ead899a4b5a755c2792271172e2e58d7d1d5313f427b8d9a9d4f498c2ae91789d43498c8bc856124bd3a6e74d855d0abe4a1a74dd19b0ab6465a74cc47508e60222748c085296d251e32289468f9309a4019478b8f921e2a744c10f2ea1251e32580fb128d36663228e8885b30b646cc4e8d9d1a2a2a57ac12509262bd267dcbe326b633ea4e0c9c1135d29062fb84512dbd28d623a8102938329044e08a3495f32be4546484f909e293a26cc6bf09b1197632e8d309d1f091411e8237234138b671682a1054a3d3a716ce2d1ea914d629a909905463fc2594c2ef04f22ca2746ca69148a0cec51c4e898c9617f21f5c3eb07e249ea742c611067d371620584070cad0cfe131833e9b8337040da81b320bd370689481b9201932766e08c9d1b893a0620392ea9cff00141f883e51e5d0da61b488768f1b0a943c64e7d80525d9a73dcce306ce324a02dc59500b539e622b84532039395e72b96c09cef45b48a7831723091f7e3ef83710fc10f161f383c495eb2bd4a3145f78bca17dc2254e75921a583a51eca6114ba28f40f58a2a9cd73fe415190d89ccf1efc1e74e63896e5c6a6afc74b1abd39761588b5297232e4429c8b9c8d971a143654e5b93de151c53047258e4a1dcc577405d8d62017272cd6bf2d893886a0c8e209bfb06146fe458182c616023e4c5470f911f7e1b187de85d3027c1744235846a52e2707c15b2a2934be07b8e0e9a070fd469743bf88020efa3cbc1cf0f2d0f4633e83d0939b03744e6444d809a1132073c6931a0500fe073803e92331afc48c4911824a244248bc125122d0db61ba836d0fc1395e0db81bb20190c563b983149cab099c2c54e5183aa5a5408a80329c9f28144fc81eb13ed3936337971890af015c26f88569c8f57c427940cb81be032c9b582b6986f30dc6144e4589c6075271cce391c7b150c29c8bb29c732f5429b8bba9c670c6c8384a579c66298429c8a569c6714dc2a18a749c630c6418b90fe9c5b0a8c7d34d9f9f620a9c7d14a4780ae00cc2488399099523264648a4719f20d8c6564a4791922f82403c8071141)) (q (ReplayFast.packedGroup 6 0x85c228882101360c144958bf71e45026eba682170db2122caa9850b17f6026c00d825d0d5a16fc2b7887288a35d3437b86ed0dd6078c06b8e63042e072436c8385071a0e2c601852d060a2994228894d2eb208b400b8e7b9b6238e2601c1c703921bdc36c827f0362122caa98bfb08da2eaa5fdd74d02a208c435f887281af5d340e381c90dee1bac37686d9071a0e2c13f81b109d6035c2438b3397f61a8e5d5855b1a09121e11886bf0b22121a06bc27f038e13acb7686f70dd6122caa9800b0991026e41080d701362cbc59940d781ae0d5429c86a297f724ac596834f17f52cce29c8c02965b2c9c5968b3306762c926d8c2a50a9524b649684448837106c2254821904208b26d7d2a309ce177a410c34f06aa2082236c46d088936961908c389b2b14e473d4b2f86960d3c5974a41812229026c6d1691b1305940b490809afb0fb41fa92829af30fbc1fb92809a0b34149094d6d8122066c0108a40988331048bb4a41ae9a20cc0a7819a8bcb21cc27485e51481353e2ae90ce9a9739047384d41864e48ca5fdcbfb1805160e2c1855f0ab63e440d29080966f012c0249000965f2cdc29c8b2e97f714e45fd45838b061584a4b4d299a5241dc0b391769a7f0134024902c9a5305ac0b190bc9a430e3c1338ccf0b1521865a694e908720cd41c795a100e60fec0198495126920f66b5883d0bae21825fbcbf71829307e5fa854317cd2fde2328bf6982b307c29c8c149a333c8c408822c9877309c6c68d94975748dc88e921118764142236c9db1da6204c357834b08da07ac5cbcbab172d0e9e1d3907486fb1b6404894c102420df431a86bf050e066c4e79403121a4bca175c6530342068c7b182eb1eb9333e66794029a2f01c4037833499c753a419a4b4ba0d2067c7bb463d8c7a338a495c3550696035c29c8b4a8c7b24ac232863c99c70b6429c8ce29a0b48e488f90531b6a47aa507cf891d56454a496c34b06aa3412495c9af08ca3322490ca0f21160bac85541ad981203b40078327119206b41f1850507da520492c4327a09e446c6da91e6835b090c46483270642345c4958921035a24b268bd5b91e3a048e152902c801f42a461c8123001d34164f68465168d309e85d8c2722e90ed68a9913322e244e41da917a99ff07bc6944ccfa9ba59b263ec6530752067c13c9088948319b41ee83fb2602290419c8a64988342f40cf8fca987736d48f44c27833e3f2260ccc090d9e458c8549049190e44348ee803901ba5294220837d106e48dc91a91fd0e760fb411b870e970741546d2912088c32e0c5f789af184e31042308c3a97ef2fdc60c4c7bacbe111ca5e4c338dde2e1c33b8c3181220d1c0cd44878ade527c14396f312320ba42434c2fab3256942764c21a74e04eca3a951a983b15742ad917498275624ba64c0b9ece307202ecc31185e017461a4b1fa17a0bbc8de40cba46e48cc82491fd054a115c06549e989e6509c060403fa2e245d47c48ca3007d25ee707946b14fd222eac6903c888b222c605437d81f20df4222400fa092443400791dc80f7187403d46e992f634822c1d1750ab645da294c583247114761fd940084ff27a413f449f9b4614dc6a6427f8f0609fc28e8daf04fe1474374427f8a3a127c619827f1842304c2a18041163d09fe61984f10a3a127c63d8d391a96063465f8f35069631f492e846b19fe14a4540827e98fb2d3423b93a70a5209fa63dcc3309e2147424f8c7d18f611942948a8104fe35e263ecc3309e2147424f8d050a522a040c6827f199e31f46be4d05986611dc68285430b95341628e84f124ba0d2c0c6854319c131ee2328d169867223c24f4bed98462fec19d8bec97ef14dc619451d8a7a14724f4c6f5093d18f66638cbd198a2e7c6c48c508a3b147431e8951a76e1e0a31ec49f0a3a1bd43c189630a4e597c29f863c8cb73414658463d88ee341c6b68b5f0c7a029c7f1451d8a3a196c4a887828cb7307c60d865b17ed254624f89e90a522a0461684f112a214fc6a149e993d2127a616c4f71a8127a64f4853f1a0d27a637a847709e227a46b6945d135e34fc66386d306963bf468c49e988d614fc6668ea90696497228ec49f0a7e010224fc49f0a3a304c2a18c2c8a3b127c29e853f183d127e24f851d1a9e150c6d8451d893e3d7c4f485430a3a32fa4f4cce117960b44a17885325520d64b9d449f8a7e27a429f853d0d3a50bc42c880d1ae213f424f8c7a9f0f0d4c6aa934328c92fe69b792b528320a54b38838e97d71a5c24f4b1f97f20cec5f546a396961a8c58f4ebd86a63af2686c6f519e9035e68680d697bf2f7c5d34c018546032a452cf85114a30027c2c35506960d645a84c4f989e1fec1ac8b369f0306c41c181d303a20e0482a91212476369690a8db523d9321e7dd95a722c52f1e6d28bc7266a321a5aad47728ca51645aa4c4f989e0d545bd4b5d983a0d545ae4f7b86b60d645974acbab324b5c03e971c888f0b0c56540ad882202b41a784469ee30d3cbb54b3b96aa07ac59d4b5b96b607ac59e497f8b5a25fa206c40d1b853dbe6c181eb18fd199e33396b68cb707ac5f344478cb6111a59ad35519f522961a5834f16691a6e33e84c88cd31a44363433f8d220cfa330c69b0d22335a28ec8a51a99111e33386610cd2111c28e4c4b97e607ac6254bdf973607ac5ef4d059a0a) (q (ReplayFast.packedGroup 6 0xa3c148828b01f252f41c18389001e09fc37b86ef1e9e19bc33a8677150213a41a38c3309ce5d340a796a904523a84758818311be35842ca863d107911460078451170e374c37b92d315020e3caa9837908d91146048800f0dee114423d866d2e9a2ccc9a889d1280e509cb5385091db6538a23dc379071e060414f4451801e1bdc13f84510c362744690866f0f8e2902228c00f0dee09fcb2f858b0c3201b469086ef0cde2902218c4df09b50df6524912085d736d480b42cba0464534875916b1b6a457a14fc5b51899089673c8d00801f09fc1be86f70dd6003c08082252aa63ab4228422586fa36841be827f001e0404439827f06fa1bdc375829f001e14b423d974d029e066c04e94a302020b2c23f400f86fa4b441be8da1001e09fc1be86f70dd61bb423d84cd07020744275822507f614b42188a812e9a19b414f86d929d20f7435f8dab042a37fc2ae8c4110060bac5978b26899b09fc1c78267099a4b3c27585a7a84e5a3a266c38f04fe0534671447b84fe0df40078379139e06140c4886108ed0a7e21e829f0e3656f429684cd004e04d44c8437d801e1bdc1be85b72b4a30ec31c8bed06fa16dc00785a7070618e4ad2851b187611ec23288f10a722b0a31cc6f7001e0df42db95a51876169c1c1969507121bb413f89cf030a062424a80330c7214b4214950519d6111231cc4151cc60e640a684f30cfe500c3a145b7801e0df42d383830b6e1134acc810f127d16de37b800f06fa169c2268a8125ae10a43a145a78b4e0df437b800f0ee20e049698c3b0b0606046c7851b2d1e58e44aa8253284e2c6caa986391b2a157c2db8c491b7a256c69847718b4e19b41be800f0dee1dc4ad28c3b17da239458f4bedaaa611b258fd5a52e9a14b42ef855f25462fdc10b86528ee3003c1c781d104fe169c275866d06fa113454092d7091602142948c2e8b4f0df437b86ed001e09fc0208379030a0e3c9e48c3b1b1e11340c096391cc62c6c20a86390a721ba2226c58318750df637b86eb001e09fc226838306fa37da230c5bf0ca6243c2308bed0bae14e473b8bf486fb5a5407c89cf030a02447a794bd12ee00cc24a89351e62565c1be444d8dee1bb4007827f1a422c7c226838103023634b299553284e0cd2226cb1f04fe003c37b86ed1a421bac36c96e30236125c59981210d1a1afc2df800f0dee0e3c0e9827f0dda348458f81d12dc6046c37586d9092e2ccc090868d09be21bcba686bf046209d40828a770cda589cad286cf099e06c461b85a708da315c5d5844d230e310c0d087708b4f2c7c13f800f0dee1bb4690866d2c4e1bac61b838f2e9a5b8c08d86d9092e2ccc090868d0d7e08c40e9863509be09d40828a772b4a074436784cf0362554c21b8f611bfe157c673844d0b4e11826ffc65312652cce04880b72cbe554ca034b1f801e1bdc3768d211bce003c6ff838104fe38ec27586f70dda348458f8b3304ea1bac36c84cf03625d340e996e3090e04149808e7394ee16042df8a2d1af211342af855b197111366048c570e1e1cec0a29009220e113487e4b339bfe0e0413f800f0dee1bb469086eb0db206c4b088e3b09d65d34b2f84872aa62cca71dc1d11bff09fc00786f70dda34846fbd6071b1936be2ad915c9b1b07540a796e29a430de46904d7d86f25a540ea85ab2c22500c4e788338cfe20ca6bcc6711af24a241f8927e989b099c2c5826b2c8d30d686c883720e10dde150831706ed305601c803d20f5300e601919507de4622601c3f307da462a338c3f31af9179653297590ce219e434185e492fb457436291608b0316044be8d8c88374c0420d844b01024e7a5a5c231045e00a403f80d2963f13ac02b86bf1481276e6fb8e73033e38ea452c8a51f0a3af2294c6bf07b904f60b58efa81372d2c86f400f871a1bdc376800f013610f414f94a70e3653fc04382970052085204dc00f0dee0e1413f809b0a5a10dc09e89cf030a071c04887310242500c98b867f0d1618d448684f2827b071c09e41ad99ce156c58f8528827b09fc37b86d9001e0e140f2858b02421bac04d852d0166066c14386bf07160e3424b81c917f610dc220813d036209d429686351ec206b431e8933982a243c29b8bec8c7b339c1a5863c835b005c5d581ad17ed243e6268539186915462a185390aa123c616c846505670acc666409baaa659c2007c6f70dd6079413f96ed038e300c37b809b038e1bb41c281e304fe003c29684151cc6235627384ea882b177c225834711e219fc3458ba4801f1bdc0e381e304fe554c00783219cc6002c275400f84fe071c04d89cf030a062414986f72aa60e342ff821700825bb43758385071626442df800f064210544a148c78a720172190c3210a86243a190cce706aa231c23588d485271afc73a400fadda09fc4c89553139e17fc10b81c7039216fc11881b1175609746ff8943088a276c6a4800f06420a4c499409b838e5bb437b86eb03ca09fc04d8c0388a224ac4394be99192255c27f8be89257101ca404873a59e13aa23dcd9505b1114624595532bea11ec264409b838e072437b86eb0dda1b641c2838d0716078c13f809b254604846ac96df0d7e11442968daf0bbe398c2754451852a4af437b81b12aa611b45d580d79936307c1a58aa518b9026eba686f70dd60e141c6838b03ca078c13f80d71cc6) (ReplayFast.packedGroup 6 0x7440e98275076a166c3218305081620fc95f806f04d23044335891907920d2c175cc191756157c8a9914505d6437a1dac63717e232a411784db181229dc3678bab0abe463c8a984cd20ed042600994a504fe062c0c3818d0db6003c37a95f90212166c32192bf076a09a448c93e1003a0e0412d9768803b003c37a827f03620e3c1b081d103a613ac00e83c90697279440c8cc506960d4c62543b5836258442c588a5010201b403e826707b60744972801c8213003c30a86f504fe3c545f8960702120a5c9b783b507025e1a1dac00f0dea06c41c781d109b6007600e9496821306c42c588a5010201fc036807d04ce525c1ed822f03a200762ad8baa8027003c37a827f0a5e122c00995992b4a4b5c9698085071e0de433684eb0a5213b2009c00f0dea14c430a84210a5e127413f81b1021212dc286850b003a07440e9838106f21b3cba680130f8628d400d8233076a193c9f082550b7a112c418939f114a25d45d588410abe45ca1dac00f0dea14bc08484b70a62185425c827f0a1600741bc850d03a6004c51a801b04661f0c6508d8f2e9a0e040e886cf0c6e133c0d88b1b08da19141da827510625db46ee82bf26de17e4b6f97590ef6137c08287390e1a53940a283f122550ed610b88a504ba276c24384d90461004e00786f50a6200740e983790cda5d341c081d10d9e09fc29781090a16143425b8637099e06c4a5296e314ee0084009864327c20ed413a80b5011208cc12a85bd0e8a0f7426d8c09002e0f9c5d543b5ae9a0244298858b04e601fc41f8f1a802700741bc96e30236074ca52800f0dea14c4ba6838103a214bc08484b9096e1854210849d0c6e09fc0d88c370cae17b42f58633086208c460b83b504ea004c25984db93ca150c1f4401394ee1b3c8c780131b22133601c92e8876b305c53b86cf084206c410b88a5076a12ce2af8baa803b04241c79639001e1bd42978109096e12cc1c7853104fe12e430a848b08da2ff4322801d099a19e433d8e45293e04fa006d145227200347c444cd8c2a09fc266893509b622944ed8d4b2dbd136e68b844c899b4dc42d5813e803b09fc029814f003a540449a8445089a276c6a5975889670e3c13f800f0dea14bc08484b90a6211ecb71811b2c72529404886150cae581c2f685eb1c8a5bca1f3c2bf25d21dec1f383ed196a1ce441b90c888db1854792844a889b37f447d428b8ffe1ff438192910dca06b69a98b3519f64cd45d3410984fe003c37a852f0916578c00786f50a621084297849d0c6e09fc0a681cf03a20e3c19a950b0466096c12996d1035a25542228d2918820a2c2ae8439260204248ba4445989e4e5429c8f7a85171f0c6948d3f188215741da41ad853e3632084cf0f0f8612cc8c980d7844a1f4a007c00f04fe035c96e85e70212071c0f186f7251e1bbc14895f11c990426007827f01ae4b742f985e70dee0424ac08b87251e501c79c4109ae6e11dc74d40d7889a0e3422681c703925bb40e5800f031a0a2c13f81e303ca0e2c37b975d0a4e035c4959427060a398c06081091c2606b4410892d1e4506b64c38b29088a3b4c409854307520d9c62f80a71679035e00786f7031a09fc22681cb038e0e2cbae81c9092606c427684eb0d7e14740d68bf90d4611b406b41ad889a003c13f86f72eba071c275851d0716149cb31849309da1afc2df8c37031a072c0e496ed051606c40d689ed10423cf42ce834f06aa175c5ff41ad8d464af40d68b29165a11fc401855b1021132e0af906888ff440c6a490a1008647f2230cc410d8a321a226c44d0516003c37b8527150209fcbae818d280e57d42368c3a889b003c13f86f70516149c540975d08ee1132228c3f707e2462a219c957183d0a2e145800f14f659c21f4cf671dbe302a1edc8f3071d0b0e2ad9180851709fc00786f72eba149c540828b280e52f2145c00f0dee149c13f818d2eba597c13a96530dd61bb426781b1030e5294a5e8c7b00fe0364161826703a20b942c084eb28c6598c2e3822f195235e47398c090d46000c37f873508da0a2c87392b7186a459c6da901e851706846a7400f85165bb400743c1a17e48ec6f29120801f0f6c007828b0dee0e1413f843307d2122c2859553251e1a942f484cb0782002cb07867f068e19b21f4c6f70516003c13f843307b6078c28c83fd1c9a1bbc30c85e900e6382c1c2838b08a2273c0c48347092a19fc27943db84fe003c37b850f07b609fc21988d487b71bdc145800f04fe131421982910dde17a4275805703ca0fa41c2838b07b611444e7818910660d1a228c93308da279a1edc61908920f6c377866f058110ce0e3828a87d311dc967861916c61bba160c1cb038e133427642918cde19d4276428b85160b0413f800f05162e1cb4f845101f6365c76e84332d3e0a441f483791ad9114633789d10ded0fa60ea8d8d07d25a5404889cf030a500c98b803325ea0f6431a432d86320cb2160cb4d25ad0a4607a81cf10e50a2e007847f2b022e1c22880f9297a386c160828f05220a2c1c1838904fe1bdc7a78c3313a25144017802d020a06140a7866f1ac25a9c114948b2d521654b03937110de340c2308ce71936243c2eb8bee88c31b3c007827f099e06c4230837d17ba03acaeb447f88a2003c23f8b8715024b5c37b93510e8513363458497186111fe22894c10582)))) (q (q (ReplayFast.packedGroup 6 0x174236847308ba1854b768a2d03ae14bc245805b139e384410b894d0212059671c81238542048a02dc66d07ba016c27586790cf613d4bac80171a8223242b184330d2e0a2a03dc00f0dea01ec0c684da80f7003c00e86f509b63844222405d9cc6266a00ec00d03ca003ca5e858b0122529430a801d00f63c54a678847233218cc95c401d801e00340e4838503ca162ca5e84370c2a071c050838b03ae1bd40d8805d0c86007426d81ab0e821d24948885f035a032e91983272415007636e801d2cd9017600681c9038e30241c58385001e07942c5827512ee5294b7680a103ae1bd431b827f099e06c4516805d03562eac06587410e9207cc948885f02ca086419382bf0ef61ddc3d681ad066e0ddc8f79097007227c20d6c1ad28ca23220b2cb7d0e7e440c850903d020e00e4070874c80bb003ca52800d03ca162ca67861f01223c54423838b145a09fcb6881c7070a072413a94bd084225dcb7686f50c6e133c0d882eb09ea136c0c689cf280614bc10a86770cfe1274038960f089a0f241c8831100ba059415c877b0e720ebc1da90b5106e44621dac3f5188d0ae615f82b901be0a8481543af8e721ec41d790ad106e44420b2cc091c720a841528535205e40cc7f9903902ca0fc407693da80bb302402e92412156443c91f924701da0fd41ed405d9c7214d4176805d0a7251ea188ca2d18122df41888487076a016471c4487a20240ec901909f240203841edc03902b64f6a1dace3915fa0bb44638d6a862344148ea9219214647fc81f8df105da115c5f342eb801e3c541c281e50b161bd413f84db031a500c33f82c084d3479c90582a3209d086606f80ed20a107ce0b284ca821311fc90540d7983a525a03dccff27c101e61508b90803b57240ed4013abfa1d1471f81da801b003c13f80130db6124c0c68521001a5664ad28a8125ae4b4c61784c1010601f433d86bf1e8601e42cd86430c9e19242fe973d003901e6041800f00f620c403c976c80f7003c37a81b1114a08641c781d3045e34142ae9153228a405c86f8db5194d00360098521001e1bd4084807b0a66003406b8269096e12e413f850b0a1a003c324864f0316061c0c686db0dea18dc267963910625db46ee82e503e210c46a28c9711fe0d4c0f9897484d3035c007800d0c92190c37a807b0a66042400985210db619cc17585fc81af003c006864f0dea01ec2998109002609fc0c68637099e229406b84b70a1a142c4ba963903e7363c0d8838f190e07440e98243020623445d583ed0769035e00786f5031a229406b400d801e1bd403d85330212004c13f800d03e612e430b8187031a124c36d88312eda377417281f1272210c479f41f3801e07cc00686f500f614cc08480130a4209fc24986db0ce6366413483db07ce0c4427543e780ae0e6448a43db84fe13241488311829a07444aa41f3801a003c0848f18801b003c37a807b0a66004c29081090622003425c818704fe063436d81f300aa566c48194630ea236620f9c00f00261b6c13f84930a420c4437a807b0a66042400684b90c9612dc0f9818d163622944ba83f10c8a363c122818b0c6e5b441a583db0702345c28d890311920a843658b932de6167c2ba84e3233e2e521edc04d1e66363c1c78c8703a2074c4b287c325d24f0c151854a86973e9484b819f228907ce6a881f30cf63662006c00f0c96191413f818d0316124c36d86731b32003c37a88a518822c6c6c7863704fe09cc233803103ea3abc4ba84c9052215740e78f89001a1f0c053834a8623004c36d827f031a061c0c5807b001e1bd42998109114a363c2d780d7097212dc31b83db00aa0c44acd890328c610c4b7984e328321b3c58d897507e209147998b4b166e261c974855f18fa5c3c1128c0487b7003c37a8b1b114a25d41f88d8f048a18dc13f84cf076a0e04ab98d190abe5c3c00643b58b5e3ccc6c781b1071e321c0e881d312ca2cdc5d580c32786157c39d9077106e39aa06bcc1d188101ee0848013001e01ec321864f14ca4afc06b82eb84d2571c41840d7821209fc009800f0dea0634452807b0c86193c53292bf276e062c36d84cf036209cc0fa8c1d1882169c182838f029a074c175407b801e004c084852101ae01ec21c8f1880f709d40078615276e062c2258d8f163620c409f87c3076a509c03d43b5831a003c37a863726de136c1a5c245194225d46948d3f07e24ba206bc00f0c2a09fc00993b708420424290818b031a1bd431b81b1114a363c58d8f33048a0d2c21c85af0cae18cc9808c1d1882509c2d394071cc608bc0698159029a33045d5855f07ea035a1a5c27f001e1bd40c688a5031625d41f88615089611cc6c782451e664edc210818d0db618dc09f87c30696509c28c806f02b205344818b371b324ba49e184672e7a152c151800d1f4a067c84b434b98823afc2ae8d9908ce09cc0fa800c821309fc00786f50212110429984b700160d2c2754109a94a004c290818b030e09fc0c684930db6003c37a81091c6a14ccb04965f297a185c040807f07b612e41da86430bfa09a479f890d0b890ed6007827f2cbe185c13a9653031a124c36d86f503623c54a9a8c3f1c8a138c1c083b487b7124c26482910697074463d4109a94a004c0c5818704fe063424986db001e1bd426781b1276e185408494270b4e501c1c7858b06c2) (ReplayFast.packedGroup 6 0x292c50a820113f512f62da84bd1d0517b620383da8bcb3cdc2af8e868bbf095418445d79cca39c46f4883b1d1516ae2d58e828b8f4d4c59a935c8b6f14fc2a189728b6b05b40b58e6c8b5f15cc2b88191121116ae70081a31dfd169e0ed8ec08b470454256459d84862dfa2c0c6f50a65152e010806f026d12ce57584b3158914a627883c28a3b0584974450f9fd206947a54505832e52ec97b44fd8afe268227bc4ff1e51139e3708aa889b701cc038883e861b4dbc1868228899b3ca427b84ff19b9132ea358e0e807700f401d8de11dea15848e444c3809a012451890330ac240d225cc2c71d3112ce56b81eb15dd126e9b7830d27c1125e2f885f90bd23a22243c467061a09ca23fd2fb065111ee25d84f088e7130421c8532888b05a422244618e124b5206ecc2d1e69004606e82a500211136342811b2eb10d561aa8abc888f2e6427e8b8e888b057c0b690e8886f10dc35a86b9162d10de56886af15a910d67208de91ce20694715443396ba0d641ad8b2a866b0d641ad8a8e810b02140438334849f093cb9e441587ca0fbc79543db887a56d21e4cbbf1a6d04f609e8ec7093645a21e0c07f0106574a1dec10f09590ed6337869a875f4b7c1ee43a981ee5dca091c12311150e9e245960f018213b215ac2a505420ad21bbc4a9034a3e0a196c40d19d10c9e12d8a030b91077e0ef81dd2775059635a8164864310ecb31401d803a30e488d831b23cd0a462458291284a13aa181c5430a72355a172ce5d17510b06893905d248647cc6da921a853f2e2c5cf41f380fa3d0a084c63303e650ca03dc50525d1003e03d8c2e801b00340078383071a0b140848acb1c3509fe6db819a821300340078651071a0b14a60810916360e241c1851b2d2a1bd432686550c8e09fc14f818d0a42229446484611e6205344778e630a161bca14fc2c529825a54298852f1e62053c0a688ef2f12142c1de84150bc904260068383071a2b2a00ecc3906320c5c87b400d801e1bd4006827f003a4b740c6800f0c6e06c416082e5053e0c0c1c281c91ab622940844303801a0b0413f801d170e0b96b9b959915025604275829100164f9a160c27f001a007496e85f31e7201f496b800f2e6e3b74792826700fe0204b38965f030e179c0c682e5088e1714a3186ab093a074413f84cf09b60c8215ccc8f1c62445a084c2b913610076006800f0c6e09fc0d88303003a0a7c08483790582072470889b1088a0ae2160c00d04fe0c0c00e8b86853f0e2c5c34109801e007413f800d060618dc0d8829f070a07244d88109057348ec90a90551f9a090c3c6429f84fe00341818b86803b09fc15c801d06f20b041c7829f08f605346be42c186f2078c0f281c70e62500c135867f0d1627a4160401d81225d34336801d07160e04188d6071ca10076ba682b9001a0c441c281c9003a509c1148150803b0c440e4838504fe5b8c24b814f00420034148801d17f60542188c2b92e9a00341c781091d4e3e04a138228857309fc00682b906220de4048838b1a2e395423d8c7b10a2500a188c303030a0de42458091139e0e3c0e38731280619dc33f8a4709e50ae613f96e3029e0ae41c5838104ce5c7215cc27f2dc6053c006830305720c44285849d064e09fcb71814f0042003418181b1071e0724b06823309b649540a8936f07810c9e13f84cf02120c860d8923b217e44847c0883726de1cdc6d4872b1c1d0c46148941286075664540958105d7122c275829109da5dfc26142b98a1a257215acf4720210a2e67685a30ab108c6362832c84334f84b758230835b2f7c5f1410993ca14e408441518d7638e2084cf651939016e64396b300b501ee2458c2080bb41a484b8fef1b6a428202dc3a722c5007636e86791481005e30a843906064c02006c00f04fe1bd400681e303ca005c02d85310a66124c00e86430c92093c4688f2111be3714aac84eb0cde10d200ec00f0dea016c298827f001a005c290818b030e071cb7680551206063436d8533003a01746cc81f504e60a4c03d405d801a09fc0078385002e016c37a8531038e0724b76818d003a0e2c0f1863703623c64ac888a506422ca4614847f045a10cc2a5878d0751016e00681c7001e00340f181e5002e185413f805b0c86093c46888df1b8a13aa02dc00d001e005c1c581e3003a05440e496ed00aa0e1413f805b0c8a10e474c82330492003c41886f504fe01740c689cf030a062448c823080bb003c0d888a5129a042402e818b0569017673d822c80b7185432b846d0c66017200bc05b001a003c37a80170a62071c13f818d001e190c0f9864f0b360e141c586f50362072426d80cb175623242ad84330d2e36949a986e510b2203436386af02cb1ac46524017801a071c007800d003a016c327827f0c8607cc0d68649070a0e2c0f186f50362072402e844b082a106417488a5002e059406541f38d7e5e24b7e85bd128506b6418976d2ca2177a02dc27f001e003400e96d12dda07240e3805b0dea14c4299807b07160e140c681b1114a032c11688c903ae10cc6d2935316aa1a3c42d80a726f2318cb728c6480f7124c0f18f192c76017414884c880b700341c58385038e0724007827f2da200740f186f503620174236864508e601ec02d818d276e146468280cb17d223246d284ff190a150c636405b836207240e381e32da2)) (q (ReplayFast.packedGroup 6 0x1c743808f0d02001c090854b05ea325426784db00ae39fc029801500aa011c0038005007a397c7598f2d1e8a057411d83930afe399c37f4121811e01bc0398007118a1464090408f800e00141d18203118a023c5428dd6811f05cc115840706ca56d40038e03045600140b98203118a05ec13e8f4507e23a1c047803d1d960a64b058ee102d20a7403f82492bea3acc31b804d11ae3c1214ec007118a178c2b98571042a084c09889008533001c00283a31b760a6213ec0071d0e023c002803d0ade4cac2df926f08164a6c76586372c66234411982551dc23acc0b4804d04fa4ba49e192512c0e1baa13ec007000a0f941f68f2d06723cda101c0071d0e023c0b984f1280e509c26782030112101c115c0070bc9080e002800725363d141f8803d0ade15cc0ac817b030205d47248ee11cbe041c123874d063615520d7c007000a1bbc4208655048a3b2a0b9c0071e1904be1138dd882430e7c26d805700aa014c003856f1e8a3acc79685c309f902c62b78d0e801315bc2df8681000e0bd40028f411e8a392425286ee800f19ec343800700e605cc0048ba529d90026058800700e215cc090821302e601bc03686890012079c1c58309001902c60b9800700de01b4010807100e617d43448573025e079c1c5838d070a00341a3830b0612152c1098d7501621494b714173800e136c02b805500a619ec343856f174a325438989a5133e26842cf8e4327b104be003856f113a2264448889300121a449fe86b10b3e13d4ab24009873e136c02b80530ade221c44c88911126167c0b9400780120e34097827d0012001c33d8689035e0484982829d0712080c25e8309001e051c115869b1cfe1b1c98285d7011e001401e8383057606f43a7855d0b550aee0028f171bf23a5c41d8ee8835f002414e86550ded04be2378009800e15cc0048121057a105437a812f0426021ca00852b2c2d04be00482bd000e10540b781772742248c1c58121057606bc097867b0d122bfc18483ab0cdd10560048121000e0af40bb812f04fa15cc20a8213010e15c433d86870ade0f742748782882b1a242fa82bd0012178c090800702ee06bc15d85eb0cae0e141a3816f071604bc33d86f306120eae007862a857b002437a800902420a74101827d035e001c2b982bd0426021c03f8083090214aca5f42bd800a0e8c5c68aff0c7a1c24721429dabf209f6003867b0d0e11ec75c83fd19aa13ca0d7d61b001104be0038527297d002600381af02ee002408593a1120604ba004c007035e0024344857314ca14c448194172dda35d4109838b061106be003827d2c1606bc2b985e3000a00242fa829b0426021c75c84bd042e0b9c119838f0c7217ac37b8657057a0eac298852f0842127414e43ab92060dea15ec2e7000a15cc43c85af093a14c4210829d8672210420a8f2e84fb06bc34780090bea178c14d8aff0cde1a9c2ac80070bd61bdc32b810b000a390c2ae936c835f0024003822714ca14cc25d95f8825f3afc3c14009950a001e003838d000e0024090812f035e186457f866f0d4e1a240908619061e1424006838b1c3e05bc2a38a8e835f586c004412f82421cc2004c0070bea178c004829b025e186457f866f0d4e1a2430c830f0bea14244528385068d04be004926f044e299400385330a6219cc48185b2801317ac2f194a5153e001c07b85f50d120e2c18595c92c8d001e0038009025e10d40d78121260a34441c48e1f0ade286c50e8a2113ea1b2c2cf871a835f002421a8007025e1a242b781af0a260c2c70f829d1436287451089f514461b2c2cf827d2e6506be1c48006825f4cac15e95f88013001ca60800702420b1437b4007800a00f42fa85e30b6a04bc14d84350c7218643478aff0cde1a9c2ac800907e208840d785750c6e37ac71782bf02c61de400395d480131a9c0028e9f1c963814a3e823d0012058c4bc83ab28c114262ac856f13ea2814500859f28f904be2da812f0c3204842f585e30d5104be2da85090d120c2c3478e1f0bea178c14b85eb0406195c097855f1e7514262da85eb0bc6142430c81210d53529454f45098d120c3c04885088b6b089c2b785bf0bea1a242f185730e560a6c21a8a650d520c3c2da86f50d1215cc354830f086a15bc29985310ce652ac2d78e1f180d1cae113856f0e5609542e2840b2bf11cae93785f52c8d1c6e74f827d84fa3812080c101080e0662386c18100690aee0bb80f728e2554c15d47098d4e06be2b78559035e2dc45b74415800a210420a8ed90d8a3caa347c5f50bc60a5c00283a30d1d186634485730c32085a377c56f187a1bba30cc61906151bce5328005074615bc77c86cb1e1626f469345098bea56c428446ef8ade362a284c267108d0f0600283a31bb205fc2f985f50bc603dc28480bf03fe0f0401380b1052d18ae315895f0692336a14cc5f50bc60a6492885588dd73b2c75982a31c451b2e0028e950aea3c2a363c6c7048e08ec75146c79dca08e475b46ab8bea178c14b800507463c147658f451d3a36ec61240b19aea083cb0480890162238a353c27704f637aa20ac005108210543c78ed88d3708ac353468f9cca3f1c97e85588baf0a742eb80048cdf00146fa8e9510463c2a31ec55d1dfd18e60478e6901ca37a230cc5732941105620a80048b6b0a7400283a30be6178c2258ef91d2a) (q (ReplayFast.packedGroup 6 0x26b2011d2710abe460a010c67b22b5007e2bc882e8037006c2db89a70a7a263200dc051003622b4037807100da01ccb2688a700a6007c45585a51326228a00fc02300ae015403880730b92536a00dc0230dee006c010801f2d2a0de40cd888f0d61014e01189d70a86260200dc01b00461bda00dc5c300de01cc28c888f00de1a9c03681e7001a008403880730396006c3f294b102e501460d887a8804717341c585cd070a1aac353806f00da17340f3800d00a20d4c1ad805327f2258401185b680a72374461818d0a72233a028c06f00da014c0f381b100a20e3414c40238d5601bc353806d0b9a014c0f3802300ae13640d8805107160e3414c835312c225644928cc50dc2254a2e6c01f0042173436581948b9b1b942e6854311522614494818d0f4d1b962a385cc8d531b041c945cd8d4e01bc038806d00e61b94b2681d90b9a25c402b8051131a11e435446e5ad2a0d84365818d12c21a9c35585cd12e2183c4f18691275a2412365c06d00de01c403986ca8b9b01bc036807100e61f142e686cb80360de4b4a45cd88321f144c686cb25ba269c35386ab031a25841a99695276a0d844ce85cd12811b2e29286b10a7a269a363c1b720311ac6037805700a601cc28c84ea8d571bd435589eb0d6206349ca46b193d622bc2ab89888d571bd43db89ea8d53117c68046a78d4e21c4450855711091a9e450853911120634403469b8c1e59aca8e468f8c4a263a08dc11b1bf6064a346d6c9037606dc80246898d5e553cacf4687a46e157c8b140bb81f602ea340c895090d19ee2af8dae8ce7551c372466f824a242c17a46679faa3edc1508faa8c7b2c941a88bf28c7328840068abb0a8a306a1b6c36d01dd18ae0788110822f045c271941c8c430b7c1854139821a04e40a9412b8eca04aa1f9c3f302da1c2a30cc3012b2117f60f793e08beb003450544dd85ce003209cc4e309ba04e2204c40911a117ce08a81c7281117ae14396e28bcb393c50445e3aa02137417a4315862a1c922ebc55f0aba492a2e7c6270b4a1f54bad4255914a095208bc11726bd132e265883685e70d5c17945c380a64e722dfcd1b0a8e14e456d8d15031a318465945b58ace16b440f45af93a61ba2106c2dd041912d634584b506150a6602a8299003a239a14cc1230716032a113c299044d16ae3af88968b4f27fc50c8a71040225fa2bfc26d0f9115d66bb85ce84ab095450345738d22559a077c7e10fb203bc56c45718fc631fa2b7d6cd0611083610683088ab3144c5f045559ede334214dc29b1475152e59d8b448a272f146bd8ba88a1f31dc6b3821f176d142619d8b4284fb09f428d444d904e1e7c3d089370fea199a002c005089913f60029712892f001424b4431800a10c2272c00527890256002809489b7001447e44bd800a3d82240c0051e3511be0028ed6887f00146cc4435800a169a20ac005128d0f460029750879f0014b5a43c1800a5d62096c00502590ebe00283d087570014a4f439f800a4afa1cec0052cf902660028098872700144464287800a0a1a1c3c0052c7904e6002813886ab00142724347800a515208bc005022d0ce6002843e819f00140674335800a4b8218bc0050bf90bd6002868c857b31d466342bb94124a74512429d87260f3a14dca2903d6294214cc35306b62d3a144c381061509fe13f8355152909fe006833484fb070c04d416f82de146a12aca1313f20d344fa422bab122762113ccf7069e2dda110c35b152d0866099818284071bc46ea41db86f2062413f400f8cee19fc0079396835f5b1c0dd81b7201505ce16d887d0616094c1c080772b12084a0b7c1bd038a059e287901682cb1abc36441478fb22b02097c00503b65c22090d2ff043100961a78024802b00ac00a40ef83621fba004c493001102c63578164811f05b46c4407985123c9a02fc2951b8d012614a8e0c808f0b6c48f40258fa21db200ac025126100261ce8856800f18444594005800e0124039806f001214644628c95099e136c02b8e7f00a6005402a8047000a00f41d1856f1cbe3acc7968f4504760e4c2bf89b5079e36ec3df960b0dfe057c7704049811e00240bf80070bd617cc34385e300920e34765805f1b8a195c07f838b01120e142918ee10d5609247898eb3062e01e202fc6f7000e017a024c00700120124462808f0bea1a242f1856f24de4cac205929b0b6658cc12a805f124605bc11383c11e0a0a6c1849251114a393a024c08f02fe001c28c8305080e017c31086f68013001c7a0868105ea023c002803d07461a240248dd701623d1400495ed2c4a0b9c00a8e5f00960e541c386ab2c163b82004c0071e8a00141d18dd71bb210847a0868105ea023c2f985e30ade15c47248009094a059c1d78f2d0caa06bcb4680ee816300141d18007025d01260038f410d020bd40478005007a01247a280b12bda589417380151cbe012c1ca81208163001c7a280051e820fbc34082f5011e00f47248009094a059c05881731c06109c79b80ff0caa0e2c76582212bbe03944cc87e9099e051c280871282e759c40474049800e0124701800502e6109c1138f3682e7001c7a0926f0d020bd4047867b0d0e342428084ec809315bc2df8637000a001c7a083ef0d020bd4047803d28e2594c6978275058a388c0778e491d9601240b392e9048604861c58ee0811f) (ReplayFast.packedGroup 6 0x394c71b8113007a012c70782e7001a0194b4687311c2a164c0be8ed105de3a4c1478ebb0486037c0354105821e041477e95191e0504163d98735009e394c2698177009e394c032855b1dee4e841c581b1070a3b440a483191dcd013e2f9804f1cde157c2ae8ef71dfa101c54c404f825638dc0828e6f02d63bac2b585690ace133c0a7814d0abe157477b8efd29863bc402783e5053a1f043df87b507620ecc210849d06ca0c1475d8f09048a0552095ce6f0aba3bf466a8f02820b39bc082855d1df90416a1b8e370abe3bdc0b1816b1dd601942b38175080e4d7ca0e84e1020a3bc40a5812a89d3157c737416b82d63bf40ba8e631e0508eea4e8f0283c306ec08d419f82c607820b5c5f302d315747374163833e37cca528f0282c34df4778413987de04e20adc56d0ace0bbc10341398ad6159c25283b280cf08dc11d8ebb0de23c22032c0651cde057472981631c6e04340b48ed102d63bf403381591bbe15ac2b485672b2604e4a6184cf093a12fc77895e91dd5019603380650ad6159c2f98e5302b6057c71b8ed12c2e13a424e875d0f5e05841d98efd097e3baa274c56d0ace5bb441282e7040e3a4a272d06b03823fc2263d11b0382413a262c4c5036e06ec7bc94ad200513168708f8b038252b480c44b587160c2a1eec48b09da13cc28583dc885320343de81250e021a2c2bc4327855a2c82172c75909890ab617182ad064e0b949d8854314d10c9e4478a5685cb150c53e42e396122a2a156ca5d055a28f2170c2b10c7e20ac948818d05c10ab653082e314be0ab4005818d14b211d4a8f42e394ba0ab4a11885b103a181450586270c7616b452c42e199a6046a156c4210d990976b438858839b0734537422b873a0ab210bc185045508260c88046810b0b9467a40198032082200fc53716bd002e005801f008214e4296404586f2011200fc0410ee6272c005801f06f256245398045801a4fe443c401f8082007c357800b09fe01141bc9589280621e400685a6808b0b6c00689c8803f010437a8994801f16b400f953880171bd4005955300820c54214800f008a14e40428d651926167c4c98bd0810b385c0428d1f19224c341b88bce810b150c2d78c710b9e2eca022c0411396287a007c3030081002e35286d9096a122c35f82f505c6002c007958b07b20e0c022400f8db21a9425a848b0d7e0bd417182e10dea0c541bc822b07b213a4a2882290b2d002e36c86a5096a122c35f82f505c61cf4aa986f5001e0e0419393c900160934a6d83d9008b08ac18a400b84ce0214245968f008a4e5c00584ee801f12d4263928f0db21a9424586bf05ea1bd410b800f07b21cac18a400f85c21cf411494db1daa203ca2885b7001d085e25a86d90d4a122c35f82f500fe085c12e838f0a0213ca12ec2e306f222ea10bc4b5098e1afc39e86d909ca1a9424582f505c216442c4825d042e10a418a44e58db21a9425a848b0d7e0bd417182e107562462263c6d90d4a122c35f82f505c60b8439e95530dea178437684c70b92020c27285b9001656122e4c5c9045250ca25ac4b50ae315c42a444b58d4a1b6434f860b09691a7e16d86a50fca27441c2838107860c244a289cf0425182e35682db2aa61bd402085390c1614fc4e2869f1b4622045e344b585b60bd426d838109691c464e18ba88da3064435340b38166170a143c28709591a7e30286011a3916d631382650b690f1e2b383ad078e1c422ebc5d722d2156c8b3442b875a4de43e7869f253e10aa305cae90c1636fa347c55b2041198e689854319f915c600682aa8aab361c2aa852d94c6198c09285710d1e1b4429689d08d1f360c5de85710dea360463f8d8706e2567c434881d16c2181c158868f1a7515c66c38bbd18fe0dc46c18d850e2e3da42b8886516c21c0c37146638cc6361a2b8cd85177a1b442b88d0a8cc700345788bbd06ea18bc6118d830d5e4c4c43287030eda36143af86630ec91db65de8d83184635fc37a8d8110ce31fa3b2cb611a161b4663f87650da2361a3b2c26b0c3a01046bf8d830eca4fe437a8361106a36023b2cd831afe0104135861d14c600345788373106a2ae2368cd850a5e298c3688cd118fe1d942a38af08ecb0de400693f9177a4ce45b046d186a631fc35c836705ae1b44a8488532a491d7e34b86af12dd033e2f885e901ea033a08dc9ef0a8627ca00dc01b023519be00d866e8aff006c2bf422b803608aa080c01b0201076e00d81da8973006c25c43cb80360f2a294c01b0a511d4600d894289b7006c26d474f80363d320cec01b03391d3600d8af48787006c1e1474580363a623a1c01b10911d0600d8dca8e7f006c703472b803637f2392c01b1a891c6e00d89b88cd7006c3354713803621fa384c01b0f311bfe00d88c08de7006c46c41ff803607fa378c01b10511bbe00d887a808f006c02344238036108a375c01b1239161600d8584855b006c15646e98036246a372c01b122d1b8600d88748d97006c48a46b18036244a355c01b12211a9e00d89088333006c0cc467b8036241a2e6c01b1179170e00d89008b6f006c99b4577803623ea24ac01b0929136600d88f68923006c47a4299803623ba044c01b11d901ce00d88e880e3006c248406f80364bc2019c01b006501b600d808880af0d141cf40558abe48aa029c55d0aed014600d84c10262))))) (q (q (q (ReplayFast.packedGroup 6 0x58e31e8be482c3289c51b835113ed056e0ad83531615056e59c835b18b5055638883530359053e245850b07ae13ba079c0f3044e07ac2a18ccb06b62d1a0a5cd9d0293150c51e4143831a002a09cc7df01dd022e15c808a812b4fd404a412b86ea0dbc656412992421a8208cc4c709ca0694089cf5503823de2083d4370c425022082ccab06a6316207ecaf91a66367207cc327053503ce9988b5306a62dea075c1c3038a4002070cce901b714dc66640af8cf21a0c276408ba3ea0ae4894831b248901be16f830880d739847718e251d9a36d475a40698302145a033ca33147227dc314800680cb0aec546406389c60d1a030c0310425013e7818065009e01ac73780ff00c23bac20094d6809f013c72980671c6e041c0378efd00d212bc39b856b0ada013c72980671c6e041c031804b0df601847758065080225b46f9808d1e06385421c92ea80df01940378e1500c23bac74084391e0501be0278e5300c6019c71b810700de37cc0578ef101b6116c04540af80c23bac11d80648117012c04681c1011501be0308eeb01c201847758065077e00ac03280610a2a3baa033c0611dd6019c25f817b1aba0192033c06500c23bac77e80671e063c44017951102d1018e0308eeb007238dc03180611dd6019401c8e37006e37cc0578efd01f610ec2b489270802013c7298321117e0e6ca6a8ef100de13bc78484d51da21b144d140af81f610040bd84bf117e01b2032cef709d202bc77e80611dd60194070c4b71e0501960308eeb009e394c03284cf09ae0582032c04f1ca6018477580af1dfa038c71b81070072012c2b6856b01d620dc39b873b0df603cc0a480611dd602bc77e80e31c6e00e42018ef7009e394c025806503fe5a341198e1501c21c3a079c0611dd6013c7298ef7015e3bf40718e3701d603cc778839907ea58ac78440f38ad615a41e240eb809e394c0e0812a81c712fcb0b40af8ab63bda045c56d0ad62c42034c0611dd6013c72984cf09aa0582033c0611dd6018e2608f0280c315ac2b3806100c63bf41f7813907620ecc71b8421093a019c77b84271be634bc2b08e6e80cf01840318efd0ad6159c1f783b108420ecc24e8f0319e614ca031c0610ad6159c0338ef7080e01a4737806307620ecc210849d28021604781406380ce3bdc20380691cde05fc07f806d0466018c71b83f107ca044c7848ef10ec20f2c5dc87551da2056c749406980d201ae02781b71ca501a60318e3700ce3bdc0b18407009e394c0348ed103022b8a034cf030ad6159c030806b1be601a421083b107e23c240338ef701c6018c71b8163009e394c0838065067a02bc17382ef04ea54fc749406981c6019c77b804f1ca6018c71b8107007a01a41f28ef112923854a8b8d5e80d7019c2f68ef680d3058c0278e530096019438383651d75019e2b5856700c20fb41d884271be6108403396711cdd019e2b5856700c20fb41d884271be6018c71b8b81093a00f4210804f1ca6041c025856d0ad6594c70a81b3280e02e404586fb0e422732031c0631e12159c2b5806107e2019a031c5670ad601840318067876612746d94063881605ec2b6856700d20fb41f28ef71de219ec75d80631cde044c07f876100da2ee43aa8e93040e0814173827504f20f7c6f94063809e394c0db80631c2a03d44b5406382f619ec75d840b009e394c03186ef11a23b446da8ea480c715b42b480fb1be6215475282a30b56088a030c03d009e394c3dd87b30f6a1d9c38f874b00ce39bc03083e300d2018c1f783ed07e20f9477e8ef71e123bc40358ebb01e638dc07580f501f638546f981b3112e0a8c42a8ea481e7013c729804b0ada15ac083819f0df206c40d9808b043a3852075c04f1ca615b42b4817b0dde23447688acd1d4901ae03083f11e120fb4ad18ef680c303f477e80611c6e59147814061807a1ebc0338e6f020a03f477e87b30e6a1efc0278e53009601942b6856b0ad2041c37c808b106e133c030806b01e6046470a8ebb011a37cc07c80eb1da204040cc8ef707fa3bc422a83cc81d708fc11c8e9314223a92030c0671cde1ebc39987bb0eb6013c729806101d2038c0758ebb1be63bdc0b1810102523b441738f0302b610f451f8e9281e7013c7298105106e133c025806500d6046475d80f30aca3b9a079c0f3009e394c53f810702860c747688ea511c24dbc78482411d2504666ef8243046e091411e8ed11d4a3c24749963903de2024b39858d05f601c417a4105809e394c0258065036606d470a8ee70aca3aec074806b046e091411e8ea51e1217f474940fd82d2019e3dd87670226041424e80671dfa1294b0b8e3680cf1eec3b381130f621c643d787b3007a013c729804b00ca15b42b5814b1dee046406c80fd01e203dc0358ebb1c2a37cc0338243047a584c0468ea51da23a4c13a86f90c32041c71b411982963bdc0bf87bb0ece044c3d987bf007a013c729814f02323bc20a7c7af0f76013c729804b00ca15a42b383fd018208cc03580e101da385475d8259049606641288f091d4a3b440f48e92829705fc3dd87670226041424e8d5c8227013c729856907de0fb41f883e51dfa3bdc7848ef102fe03fc20483cb17723a9476882351d2504163d9803d009e394c025856d0ad6041471b81070df2044c0a4cdf3011a04ae2418e14822704143d78733009e) (ReplayFast.packedGroup 6 0xd61bc827104de12542fd82171d8a0b6c0c686b3002a1bd414c94e10e8a01b429880f502a10056199808305b60c24748864b0c8a1b740968e11042607c41cf89ce8003101c16d800106160604187825300da03ec0808015033e00d4138826f00c21a9c18a403585b60c2c1c092f680030054203863705b6049417386dd02f604fc085808900da00d46ae80d901fe03ec19594c90262018c218956f032a4bdc6f18e21062a1b440fd94f90602000472b811a800328b44378dd11ac6395c000865f05960fac0d2815d170657140d6831b1f5506562fd827104de1c92044c2db02f6049436e80890bf609c4137819504163572177c25b0bbd082e09884bf0e49065620384310a2d022616d810f002a1b741988309087e082c04f8089032909361268249061104fe12b86fe802b0b6c09286dd06f24bdc10b85fb04e20bbc0bd94c9002a04fc21896491aa50bbe1bc840705b60494185830f0302094c036803501fe145c722857684af095c4a5416982f60f0a0a9c03302a60d540b440f981f22702174c32714a50b0e1c996d30cdd0aee14a874104290ae60068244856f3bb4122429d89961374559429b88ae114c82c428f8bb2341a13fd5892e69092e6d491b505e248ea103c9ab040e0684811914d0546457a103d0a7213a0a8c7fb4127824e0bda07bc27f033e03dc13596712c8e0a3c041820f2dda164c1bc818d2806081c33b868b049655b4297428f833e03dc1359647070a4fe4a65940284ff067c0bf838527f2164c13cc18d001a295a125c2db01ee09ac1a1968d2c8e164c9b786bb0be9078609e8cb91a0a068c7678fb51efa3d646f78fa8834b0b2c826923b1f86478c90381a31071067e135973f0bfe1bda09dd6bb037606dc7f340c1a1be3dcc87190ed1076435a05ac61508950266196855480f3562473e4053871a0b140298e1b0caa19343238383071205c474d817b075e0a646d9810f0756142c03c86b1013256246a9823880f305ec96b8c131c3a15ba029c2c5058e0e3402980790dea02d41c486550a5e175411a857101be035a05ac0c1031a003436d81870169037e286850b053102d61c480b481831b6c06086f500f2014c1c682c5058e148499f83890c8e193432a83ab062e1a044c18235184e157c0b3865308ae2ad2060c2c9058a4fd4b558647090101e616294c100f21b6436d88db0a5e14c400684c1026612e42fb40b587060b141c68f010c8e02d203cc38d2c8a043c02982c507120e0c323864d0dea195406b8235016a0b6c97b8079061102d61d581f905d20c5a029c383071a06c499f80c1286e59140d782c52982014c17381d917125ae401b83890ca219547ff893916ce0e52029c1b1016a030437a94372c8a2a049db81b1267e0b141c681d90caa035c58e8433189e014c22f89de818306c416294c1267e0e0c1c6816e816b06c418a40a98dd624fa046c1b1071e07243a880cb16da03f2029c45d00a60b0a023c053159e4602008c29b14a50006000804700210006023910b01520002023c0b5008e442c0d2906d201a44841be824505e2023487940b5808e40340c7838502764b5c875807d1e86092a023c0472216403444a887d06fe4dbc87590ff06fa0a8c5054047a2160e148758191031e011c33e82e704ea403406f824b03c2187405a839d0626067c9b78825041e43fc88b8e290546161c57291310d8a44bca64817b018224d20f0d4bd03c2595a125d12122163dfc14a81a310724dbc87f41e18702063c35593b4834b0e1487540a9a24209dc13d90f31efe5844806808d94164dbc1254011a2164484000827b1efe597c20c858b00fa1cc4875818d06fa20542914001a2424034885833703220004875818d04f202341be882525a643cc173838122523704008408da1d60784806400181be0004b37906d1efe06940468839015243fc38e87ab06ba0b9c178959121e509e60c89121222e09e4000966f20da22547bf82ed034a091213cc18d201a43ac0f0912106fa068c7bf858b2cbe595c20c93b484b3043c1de88ca84970a8c87f4001871a442c000946d22420e34885900d04b2092c88b4259870a44a480682a504a23dfc890827b01ca090c15b87770e3e071444b4001870a09447bf912104f644a407296ed05ce06c40e4900d00020a948798825112e445c39382432e610946b769617021e1cc4b38809127f218b2125d6ed05ce0e34885882506fe43cc89481c5000106ce0258bae8157448c82b81b322f90196292824b14ea092c055806504a2282454586912872216c40d8a0b147213e4537873d150635a49c54065849609441228a090ff614ac0328a8b10b21e1c53e86b714710946295853714bd02ae29580ab04962a32055c0ab04a20d444df8a0b0d2219cc29b8a2a84a314dc4fe424b8a4a2ed2123c36705ae1ae42174245942e150c51240e981d21c1a120ce6b21b508fe24c83a0847b171c67d416182b6058211dcc4f1ddd05f62d0817c8473236c1e84235801a09fa118c6970ea5088e3498862843b06c41b6420793aa002a102c4172a65033e2fc80ce83ff073cbc641e98302398a0efc1d903bd06d614a894c835b039446b419f8afe1ba2008c23d00210666123823082fb581c20d401380263282096c12d08dd05ae8b190df063645120b1c16b0dbe058c1ab834d167105ae5a08c5b06922fca0b4c4950741)) (q (ReplayFast.packedGroup 6 0x4d2a060c0b91a62180403085ad14a601040608d232696258c2938b5704c60d3c63586b5101610a43ce40c1817214dc68340b9aaa6024a04cc5ad0d264c2c073897f108a0b340fe87db2dde0c3a049c7eb0126010429b82b2812710342aa408785a23d6c13183492e95018617180a500c202e404c8087012618e437a89af01822b7c0718a930c4610dc98a8869103a11f41588aac81c711ac2cc8af7086e4c5443487cf161a22e457540c1831a02e404c80c1196e319c2be8bac8183024c31c80c10b32063404c86f5135e11ac0718c590e22335c99a88690f9e33bc45c8cc881c71bd44d7846b0c0a024c31c80c10b32018404c86230da6038c6418b9904ca03941e3806281cb103c63b40e388d6166430d86fd10d221943cd82d70afa0d045e18bd704be10aa060c18d00c202e437a89af0132188c060846b01c61704072854316b50396311834f050221b45cc40e38c4631645a787110d720ac4b90931b08f9030665b8c671ee2152a030c06101322b240c688c880c3026429c80990f4a018205cc0930c7220040058ad30133024c31c8099100229e204ccd35013232b46e18411008233e436b86f5135e02e45f08265104e1e7c3738dcc81731bd44d786251ae102660208cf9195a1bd44d78d350dae024c31c8be10c4e09941418b790b32366c6e684a71ae1024e173800d010e2cfc58b40878a8e1742030c00b19c9017e02f800d0572021c52b818d2eba0182043c05f001a021c02f8279001a0ae4030ca0b147a2be44d4854310ee291202fc05f0dea024c0a18099100202e406080e3152201842a1865a80c3150c63693b100c1038e05c8cad26963214067d3b100c503060eb805f0dea024c0a180b90132200423b82e707160e1426781c7071a07940d880cf08ca2d6464d854301ca3a349a5858b01f2038c5a980a714d63f440608fbe81c70cec0718b6481f303e467c40e580be026424980930716071c1c6861b27e6039411440f9951606c45bc858b01c70d3c05380f8819f1bd40a180b9100211dc159865b08d6326c0678cc90dfa21ac382856309ea1b9471040cf83d632f4065d3b1198502e64d782d90a860af204cc09300be050c56982b30a6e0262049c05f111e002c02f80cb2aa61bd436c81c7071a079430d80cf0172024c1e78297041e18d40a78750819f186c1c693f329be04941c592a31ab60a54136820f0ea2033c09884c10b860f4c39240cf93220ee415d40cb80be554c065888f03ca02fc07180cf003e0b9c1c58385099e071c1c681b1014e03e41a780e081f33f147bb8fbb01823eba071c05f111e2b4a067cd070a6e348a065c05f2aa6021e37a814300df270407c82e880bf0e2c0e381e300be585c185867f0d16391c276405f810e0e1460981c90dee0e2c0e3838d00be19fca9886bf06164af4128810f00de185403980cb2c8a014427580010cda3032065c2eb01c6113a037c53102a1017e043848b072619b40e384ed03c607941d381c90dee0e2c1c2838d07ba04242de936f060e01bc12880e32c8a1bcc02f8e39019e36c478f408d85ba3b0a043c4930716071c0c580870ea2023418587410cfe10749c984ec811b1bdc04387512f120e340e483851c4206341c581c703c607940d882512c2e142c27588df07f63c6404680fb02b61a8a043c1c9070a06341c581c7071a06c407f808706120934107808d9352052c0654087810e0634249867f136e0b744d984ed0dd659141838249011903fe0e3838b092607241c2818d0db604941c681b101fe108c27682f50a4659141668b6d060e092407d815b00c6032c11693531192048c306833f0e2103fe0e3838b03920e140c6838d03ae06c433f953106160934107811f01f6056c03180cb03524d4c3a487ec81f703cc00e40e5ac2e509c5e0830a819f2b4c00f40c18632057c23040bb95a6022471c836301c1007e00f8b6a815702ac69e8ce8815714e406d40a5860629e2044cad30a9e3262031cc9f00c3150c63940358abe156c84040158c86192418b4001802a00041c588951ebe00d2000c01500c255ec1bc854900c255ec00080150786192c322852109b1018600080150786193c32a86f505b61b74199807707020cc43a2841525ee5624b9e965500c2033c109830f0f0a018c3c44061831a14c202cc333066201b201ac0ff0221005616d803525ee005400086dd06f24da43278381087e0c249b796d12be613aa01ac655068a005402c8745006a04949b480cf05b6124435f826f0d6609ac13880012742018437a864f02e602ec08783010066018c08d8de308e6022405281b516e6157489d8b69230902962ba8123034638b42ae8fb481132aac5578a9b155a139c55840638f86302431b84a31d1e370423987f31cb224e40d783f700c611d40ec80c11c4e1472031c0ab098a20ec2ae913a80c34e84abd4059806a005403f81e729c100d62f886dd04d60de4237827104de12542fd82171d8a0b6c0c681b10d66005426780010c6e0b9c01a85f3071a03fc24184eb00da0e64119833108f24f94327887900ca38e402c8e2d1b3e3d4202ccc0900b2032c160858f006e05b4030921f24d60fbc0d64061806e0e5436280a506062de202cc12300b20a9c15290f523a2476c03091d680b300dc604805901ca0a84779827b207240ac0b683f725d1016602c903b20863ff4030c15f0331) (q (ReplayFast.packedGroup 6 0x3d5c11541ef86a23a120e6caef160a08cc9fe8ae6833b097c0f58162833306640e640b38c3a4fcc059803282e705cc10d4199833214fc545419983da13e40f5899682e7066408d855702e506660ce8199031a27242a68172833b07ac0ce412b83622b240958be0834f0d5c1a481a6822f049408b41ad94da06b414d818d093d06b60d68cdd06a62f240f7885325523554644429b960215146a641ef835a4ff46d3412d814e04b2034d39300d105de1b88710817b32ec2a18cb0811723acb24808b075e0e340bb847b2cee024c79285230555022e1c2847b2c9214441c6808b04a21122045c3850b66120c006878309e20ebc25d8523083a04c42f785e7083e00cc05e8dc50846071c0d8838b2c9254c40f78dcf01161aec5cb41c183821b1a147c5450a8e0a3a0c0c1970a0a043c44a41558816060403640db8346036a005c00b02a90416005810482b7002c0ad4235801608d214bc00b26650a5600582e481fb002c07e4161801605820b1c00b02c503ce00580f2850f002c57c42278016089a12ac00b04a90a160058bcc8407002c101423b801608ea141c00b07910a060058c9c84f3002c239427780160fa2138c00b189d09be0058432847b002c11e42698016140a132c00b1a8d098e00588cc84bf002c4ee425380164e62126c00b1915092e0058bd28473002c665423380162bb210dc00b1511082e0058b7683cf002c6b741ad801636b20d3c00b19ed06960058cde833b002c51b41998016290a0b9c00b14bd05be005852e82db002c58c416980162a320afc00b173505760058c7882a3002c657414f8016376a0a5c00b17c5050e0058d728283002c5bd413f801614ca096c00b18d1048e0058b50822315748fc410d850e2e1a085cccd0a7a3382070c1b101c104260058530820305dc0b440ff895a05ba07dc00b164103e61258e1881ef3ffc1ca81ae81cf2afc1ab8a9681cb0e040ce40e38c8e19341d540559686150c59e40218042157402a40e18a8a396a06dc55d03423db2067c57f27e9033614d905b08b649b2065cd4d1a7232fc19d8c6e81830d6408d40bd805202f402c817b0e8102fe1c680f6817b01b402c808c80c3157c03040b9831619ba056c12304d1026603e9368812b0ce476e409380161bda043c16d0199021608685e32b2501862ae90608083185404083ff0c86101400a83a1089615fc04a4025801614c4032852e803f08e41a283ab0c820c5a007c1a12149002e007800b001a0092005c01f001601042a184b28083151c00f400b803e151c030801f0016003c012800d066e223c37a8aa10082021455b8ac715e6219c55140858d5e13fcaa4854315cd010600f8061001e0cdc0058025001a1fac44786f51542198c27f854715ba27842a9400f8dea010419b800b1542018400f80410016050c092972305b6021400789e10cc613fc34a85530d12169429f85bf28c63492007c04100c2007c16d81430a86151c30286af001e2b9a042c88f00150106020888f003e150c02088010cb6018400f80410dea02140438aa10a86032a043c061003e1bd4400808503d6150c0438c5f003e01840f580ce810f018463a801e810b150c640406f927a2e841b88c52808301842a8801e804b007c0128041048a20045da4041804a01043f5800a8083282c0f6801f0c5e0184357836b04ca4c4c432879b2765009637a8025149e010403789fa808301040128a4f0c0e018400f8a0b0c5e1abc005884f05c101be30d8025003e01840088a2904d6213441a8a4a80831bd403740258dea007c1568a66803f007c37a8a87003e0ab4043401f8dea021c02086d9003e184c053808519ea0d3c13180990dda024c6df8197004a02b4006876f0c3e0a141e081fd021e180a049c085013201040494099803e01040428cf5069e09d40438421013253fc32e925e8133007c020808519ea0d3c04380a71f99021600f8275010e1084053846b0132021423b8fe3239a02fc05e807f0052084a042c087084211dc05c808708d6007c053827508420104b2f8fc91f660d3c04240b98dda021c235801f014e09d4210804100c20abc1c683892d5630ec7df8fc92c8a0d3c7f084ff0d8a3364aa880c08133021c235801f014e09d4210804100c2026405c80db0a4e597c0708fc91f660d3c1c68cd9187613fc6d98fe081c3021c210847681b7036c23b8fe281b753fcb55922c81730264043846b003e0ac413b8087003e029c02080610eae554428940998082021c00f80610132030423580a7084209dc13a80b9017e53fc76a9260818311ac0538613034e20b43e5876b2df210b467485dd2f0502e60fe827710223f3c76a92cc813316b46dc8cf12dce02b200fc099003e02e44b180870082018430280c11b7233c40318bd904ca189c22640c188d618140608c5d19322e7436a84110b6903062d6846b0c0a226c31d882d0f3603844138bd50a6e0a7a05cc087013201040308d93276233645e281411a85007e020806116a6007c2848b64803f223c00f409996ea010430d82d92aa2086a049c52705b1021e04980871a55024eaa98093008232ec04c87eb19d1026602080da810f01040438cbb1a1a01043f58ce90daa018405c955319b213fc242970d013102e66748a45001a14ec56c40878dea018405c8a531a620304607800d15c2021c5ab80e3154e348a071c04112c6) (ReplayFast.packedGroup 6 0x120c06880e781d6131a068c5f3009303a404980d10096039c0244131aad2437a024c04b00925dbc0ff94ad021e09f2093c1271cb103a604988db01d24ee42d1809f013a092c1238255024f539c06b40e981260344074804b1cb20e04153410d832e236c33a867d0a3e043204ac095294a1fda091c0f9037a07147fc411b81a203a613b80930a8a012a073c54504ed03460f6824501260a1c0258369141503062a3804a8127024c00682b903da0d341434093801a0a1c00681ed01260ae4192899681270ae434e800d03da28e43398a0a809f07ac091404b8096024c0278ad502da024c55f8a97253a21643c380e7161e1adc58b404f81262b540258abf009e05b434e809302360d6410a82ab15b1013e025809315aa0c540fe8abf059e05b434e804f260e21643c3809315aa012c55f816d162e0304118404f82da183c57093b70236049c57d404b812605b41568ad9162e10dc34880d110b220341548093055a2b640b6804f01a2216440687dd086e0b6c56a8895061250dc9b7804b0236500c110801c81a305b49fe8b0e80970e1444a811f05b606440498ab1162e04940b6804b01a22bec098834502360d6c54b81630d560cd4587817527062c4a068c09302da5b6c581946316264e0c587404b912a047c0c8816d01262ac458b8691116222d400893a302d61e8c0e68afb09fe5b6c250866526163b2425583f10646501c24480e9009603440bc41cd800204c406b94b10abe497a027c16d01260ab456c8ab1160e046c0728a970c220d6c1309479009e216c35e81cc85530004008831f07021b2415492f6855b05b40498b170d222b5408d8353055719cc558416d812605b2154c59b04bd024e2a181cc80cb0194049408b8116024a072c0e50125086e10d80928083010404940018002024a00ac015012502d605a809280af015c0494017802e024a090c12101250a962368092853b5cfc049429986be024a13fcf1901250996792809284bf3c54049425d946a024a12dd3850125092e21f8092848f5db4049423f9d5e024a11bc74501250856441809284271bcc0494205af12024a0efc39f0125076ea678092838755f404941c19062024a0dcd37b0125069e2de8092833b16ec04941778c86024a0bac6330125058e30b809282b7185404941558cae024a0a3c14700a9001e0ad8a0b001a0b6c0aa8093000e0de4a0192f7000201145f08b231e2a136c03286910dc6166c356825c808b5624022415b831a38f2032c2db25ee001c0008f1505de562403241558296063429c824a827315145dd4135808e0a94030868f203d04ce11b8c0082534fe413f41018a6a109207ec21d027103e60e181c0810f0fdc04340e3831a076a06fc1b10539033612d815480f3123c1024073883a08fa00cc0390031014e1b082b48097012c0ef404981be45bc0e29016806b00d4867855d20fd009618488030aba01247138a0e8047174c0ad829704ca05da008c093000f19541c1805300220e34003813f00e60b140118f310712589415b89a901f25624b6640078caa014c1c18073141600441628079004a03340a68299076e085c0f680071d19033603982c907060e34b8e402580f201cc1c18053058a0b1c164838d004a1064a6080b51e6206340a68763147a26a41fc80cc80f301cc0298011058a0e340cc8529031a0092039c65500a60e0c1c680fd00a60e0c008811b058a0b1c164838d02e236cc99f80e300f20e242ea82452a0a0aac07c811502ea2834012813f006601cc10a40df837a5d1a008c3830202037c00882c500a60e3450583892af604a408d80d704760dd4023412994ae063406b8047034e097c0ce817702c504060088053071a0664080813307860b141c195892a0a014c12282c9071a00940c680d502360e2432a81290ca606e4030413382020044162838300a60664ac49505048a04cc09480f9004a063423a4133858e5a3a080c10f00a60e0c008819925a60e34abd82c5026a05ec0808025031a03f623a804680230b1402982c707060e2400881992b12019e16d806584260c22008c01107120b1416383832b12173410995308023014c50580df0ca2191c32a8389058a0b1c1c182af03da0044032830b061a3bb414380fd0cfe1654033824705522a0a032c0531416037c1c1838d02660a64bc484c114b63ac41b58d68802307b409293e300ca5aac00889a901fa4a92132c23d06a208b20d3c1a704c90aae72c8fff05da04ea0d3c1a70c7109961328638825304a41838244809b01340258ca303463dd2153c09300a6205c1c742718a420c5211ac2710a8e08d214dc7b90585051e1b9836f164504e609c81470535001e1b5862f1c9e001c14342159cc608fa064c4930db6539c72281750a324e4c05c408b8b8a3c62015c38b011602cc0cc8895071a05fca7684f1128a0324b25967706f20ff41228217030a5624015848f2726085438d8f25109e339a059c08b071a0e2c064800d055653b4278894508060ff415384b1040a0c2c2ea82df01650aae04580c903ca05fc3f894ed09e22514b3b838b001a100c153810903ca0e340498f151e865db42ea42a78b720c2a14dc21d153906560ca92f6846702f41a9828282f3400487b82a3220504b609680548093457c18081792c8a52fc2608021009208ae327809281cb38442ed93f90122262c072421b8726)))) (q (q (ReplayFast.packedGroup 6 0x5540ba822f04be00341738421070207442ea86cf181209d414e84410086157c60a40439952117453b808f00864ba43e9855f08ae404a021c0b108c60fd415980430509023e654808f01864ba423183f507da143c8fb40c398561c2c3ca832f22a2068484f408f88ba1a1c19787930efa030c15f920c80df038422e812900de0044010406f88ba0384157812901ae063400c800d0a4a056c09d815502ea388403780470702175c654808f0ab604ac07d80ed003210841ad8131057e0fd43c087d7023211c209dc45d01c203b409480d7031a0064006852508321b6c2cd8015049e01bc02383810bae023c0958353099a04c612180fb05ce00641a9835b0cc20afc3bd879125aa0cbc35a86690ae6210c3048cf080df01bc11e83530e220a842af914a8257094c134408f888a589404741298a4a13c2080d3710cd5038629280e102020634065c0cb023314f42a18c8c81970acc29f80ca822705741a98c5082030e1407085252c2e012c06096d328de0124068838b0e81034602580190122025c06840e180be012c06080490a4a0384b0b85f3290a12d2070c05f02fe1494402851881a3087408c40c5803208ec2ab826e81830e14033c0110362019c1c793d101434f1c01c40678716007c39885f30362001c00c806725ee00040c0889509061c24b0b83bb051e044a033c0190be6001cb7684830231001e1b080670182001c02594ad01aa4eac99f80a100fe0e3c09481470c2202841b0826702564bdc348825f0b364fac18f8361055219640b286ad0d6a13fc26d8c84800f03041b0958900ce001c10b818d0032003416d92f727f21acc0088045000258441dd81091ba20a848f6866703464532060c36100ce0304025818903aa0d8400c800d25ee17ec16d95890d6604940c2800700ce1b740088045071e15d405683330342054c08084c10d7503060338361036203049e8816c8183028403380d1003e051c1ad801880cf03041c5838d0032505c033804b014204c4a17885d0e8e0d641b085f32b12075c241801f0352051c108873117b606fc4e340678182505c1b0958907164fe403340c180be3d7a05fc0390095028609d814b06de054200cc169014202fc52a8018817f14fc00c40a1814214e400c40a18142017c05f818d145e03041228019003e27fc94e885325224cd450540c180321ae41bc801114e621341c7869110860aa205fc1490031028e092817528c60b7c0c589188143030400cc9bb0f9a03145458691017e1b6c00c804903da28e416b80a1014607bc2f240a38b3600446b486bf2ade05d4102829905be076c1ec83db042502865458019017e03142928a532846216c3e793790c1e028c2f28a7d166207f40e080a1254e2982051c01903da28e416b8a8b0d2207ba00cca8b017e03142928a5328462164307848d003e282400c8a7d0e52091416d83930d5a15e200cc0bf15160384283801f141203142928a53284621643c3885b0f9e183c24e8691113e1b1453e8d690e7a2984122823b254e5964179820105f2028c1d282d505a60062070ca8b017e03142928a5328462164406860f01c228e45f582450e7a35a2070d6b10ae5031653087cd151629a427f86911d1a007c0c68a091416012ca1c82610c62031442d88590eea2034070817304890386505812505b6518c51c847526062a0a05fca61017e29a40708a530d360eb453e40e1ae6e05e205fc17914c2124c36d8a8b0d225cdc96e8a530bf617bc30793af08be216c42c87cf101a483c1d180e1017e13d42a2804b031a1bac02482dd2ade29f41118a82817f3a6c05f8a4c81c3017c0704179833229bc0c68541009505ce5f58a3882d305cc0b440e181c2012a0b5c345092d001602480050782043c185415f870200e209dc37506e6057a09cc41322c1048e0d3819d00d903e6b5c81b703763d22072c67f2a62110c18740bf83be3a4204dce0f063612a204ac09b0696017418d897a8127037c7194077a0ea037c86e4017802e0a9201cc12301f2400c0dd90e0803f03941bc831501ca01dc05f83790706067c1c0826b02d603ec10a936f02c61b74a56804b04ea063c07080930f1604e42498a3100ea02542ce8a7712ce05e4367813b0e2a395c01c92e9003e0fd40bb893882f3539c08dc55b023505b6008838e82d72a0496b81f3131504e60ec804a81cb02fc008838f02c6333a03bc0e5031e082433e81910bb609ac97b838305b60b9c36e8077070a225445b820d0d5650dc9b7803302c6086c0008247002a52b46048a770096378c49c94b101ee13ac01e83990d1904c60d887f917ea0dbc5c2411ba042452c151915c81bb043c5c340438cd23d4c2b9884b06a6182440d87691989010607581e503c6058c008804916da0c2c3a8868b05be01046ad827f0b860ffc2db83a08083012418380eb16da1d44008816327e6048402f80b3038e0a34b0380dd047a012418582df0d1619fc0d8812505ce59c42f58419276e077c0208175195201bc68283530e223bcc080920500864422037c8c909fe01bc2e540ddac0e0124185867f0362049416096710bd64edc2e5854301b903ae02480eb02360ea418582df0959046e0b180490022356412385f909fa03ac025838b070a03f4083811881d700440b1825881d317e417f40d19bda04c2049c04b2af204e2024c049070a046c02480930096) (q (ReplayFast.packedGroup 6 0x117c05c406b8092064c08e810f07160a6a00bc01706d62a9200bc6af0c5e4c4c432870327fa150c142400d801a00e2004c03903aa0e0401c80110f86003417381b1002e1b6c0c580091ba21484b22813d004208ac125827903f207049b781e1145a15748a8897d01a9005e087803900220034336974d0336084c04f809d0f0601ac05784eb002a092c74d8017021101ae01c81b12c8a36cca64850b04b601ac9b793e104520a2c03f855f08f2374a035c06b0596092c2af8dd28013043c01c80fb00221f0c00681b10132124c03a964529924b7437581b308461aac004808d0d7e08bca7c82cb1ac632a432f81dd07d64f0c03389aa80eb00e40ea800d2e4e1b94a4284eb2a6201d496e95f31d3501d60088039001a38840c586db0a4202dc654807508ce092c03380d680eb03ec008803903620784604813d0f860034173827502c6170c1cc807b00ea03a205bc2ef07fe171204cc03903161b6c07d80110f86003417381b100ae04f41e1851f0a420264115801511a6040c2eb81f903c2090c13a80e1057e1b043bd81230f220864194832f0b9607ac27b409981f6004402b83c30a4204f401c818b0db61f0c00682e703620264125827903f209d40e0936f18120784516807b035a01d427d88f92b7101ee497807a8133004402b80d704fe019e079816080af59146d9817b065659dc13293b4807300dc01c80570702031202bc0370072043cbb79437017d00e601b803900ce012446d810d0702015a01cc04b00ce00e4a56851b006e03f2033c03703fe0454025837b01fd00de46d804b003e019c1c08345006e50dca738797112a0264138824b046a035a01bc04b00ce0e04008810b016e041cb22881701f63ffc38a8e5901f21f0c0d7824304f600dc0d182bf17121dec3bf94d107e624e41158b1c820f012c0338381003e22541538106816f012c0338381003e52b405b8895020d02de04880b700fa597c4c593b7297d042e0258067102e395a04cc04b170e395c0488099016d041e11a8e5882030034069804881d701245b685f90bf609b4075875107160e14020830b0e821a2c76240f7852e150c05c404f850604b4053804f028103c61408ad301ed03a607880e90e2103c60f38543029d03a65f08f6b17310386074829c8183095ca70409781c2015200dc04b0182012404b80f10c56006cbb9830a81ef14dc0a140ef82224522076c4590215038606f80630d3207bc62a853f18b9037e0a8853f04990356197879318124b9c2ae91472036455c6da90e280eb0784516813d01aa157403a40d58f863024197879325ce15748ab813908a21c8c7c6405180a21d0a062c04905ce012c00881d9071e05ac46d96d31cfa0ef4087976f286e00cc07c8b890f86395c04f80372962005406240d38182012a02ecbb100ba14f45e540cda76e065a062c0f71271030e0088a2d029a056400682e718121f0c58d8d8f03f2016c13a92e9057e1dec3c8832f065216c42d48ba31b9102c66bc83e300964f3ca13851909e205340bd968b0127012c00c818d0092062c1f18751231e35e41c181d30e820c345be967f007e2eac0d0800b21360a8c7fa405d97622eea01fc03f0186017c015403f818600f409f85212c8a127425b805d11d63d0c696894511d6063400c818703161b6c05886cf007e024a058c3812e3900fe0248019016200440d8845d090e097c2bf827509360e4402d838f0abe16740e9803f02ce0ddc22b81328163004422e801504fe1752049c0111b1d0176061803d027e12dcb22851f0a42017203bc4e309c201ce03980a080bb00440c6804903161d34267849d0032061c22e808b071e38840e981d100ba157c03b405d8022133c0d8809300ba037c2af90de8127004426782330016117c089855f01260902045c0110092006427a831f07020cc4045965f0a3608b4464823d01621a44aaf94788117142c024816301160e5cb298100818700f409f878b0926012c36d84bb01860e2c0608049020e0a6c1c280d081871e2c25d80190926012c22e94e701860314a5685470702019c077851a818b057c02540c380321b6c02b82a70092033400f823481730064131835b069e08e2050c6db0a3e02e202bc04b00320a6c04880971c1100f6061803d01c2015c025837b02ae028202bc0c3007a038422e801f0a3e012c29284f100ce015c0ba80d70d520312061c03d00960384292845d0186007c033801100ae0e0440b8177019a031444a94372c8a595c275858b002d0336093804a8187012c36d845d00920dec10e804b008e501c08b80d5007100f636d852500de061c20c845d007a05dc00a818b003200340c680e1019a05dc36d8419002a004400c800d0086030a066d645284e501c0668487041a2464a7c40c383160064006818d08321b6c3728021011e0e04b9381f901ca594425e4043831610640e780d32c0e501c05a86e5133500f60ad806f0022038422e815502ea010c01e81cf02fa13aa01ec45d004203b407d815b02aa05d400c800d099e063417381b10a4a023c1c0972703a232a42eb80d70cfe04f4275800b06164c0400b86711c42595c2c58275057e11fc001c2bf0ef61ce426192e9007a000c4938145043e43e2047c135053e150c2ac40438a4a01bc0c58019001a00440c680e1083213d4b229427280e034c02180c92e39010e07d845d02b6) (ReplayFast.packedGroup 6 0x58c9f9808100fa036401c81710242003c0878de7297e1b84375848d2c8a130406b8021098619ac11980032caa354c1f0838102ea04f42eb812f048600ec9748c0308d2018407782a300b9000e00280091dba03ec00d80492cbe00440b193f300720484b29800f1bce1bacb2284c30042035ca5e807d297e13040d880d900fe020413a84cf0146002c2e281351af207441c08a2d027a4ba4001893b020a005c031400f800a0024b2f8edd0022058c02493f3003600e40909653001e081c3758e38801f0014004965f1dba03ec008816300924fcc00d8039024206c4a5e80d900fe020413a965301220b9c084851f027e061c24e800f007e12dc4758c570cd601dc14993711812171404580930d9e28b438792e90e5e42947079106801f006c024800500123b74b2f81630022594c0848039027e147c9f98121024a132406b803507ce0684112829f0236259a004c00501f6006c0248011024a0b9c007800900722e1c6c781b103a2074c084851f027e00743e1818b093a0e04183830b0d9e121c02d81f126de19fc13a8243012a0afc3bd87910e5a1f9c194809b002613240f080db07ce031c268808721d9004e07d80110036012400780091b1e0e0402d82430072074436782e703a61f0c002801d170e04240c5848704ea0afc3bd879106520cbc09f849d060e4dbc0d8809504660134185867f007e12dc61d8ca104564ba458d81b90b5216c436182031b921f8c5c94009801e006c01c8c4503a60022007c005003601240088125071e00e4007829d002a007408782fd002602a40118ea71e0e0212009c01100360e3c0248005001e007417e8825053a042429096450db6004a00ecb870212148436d824b187600fc2c140158022003c14e801b2e9a1b6c00a851b170e1484125822d047a30ec1ad803f01ad0056ba686db00920b7401680290062003c00d801100720e3c19994e1000a04dc412848d03f619bc00a85230bce17bc11f848d0a46293402b8e452a061c341324015801e012416e801100360e3c412974d0db60a7429096450027092c012822d008d003e00d8011007201241c783330bd202740078031005a0b74ba693f303ea07c439f81370e9e5914260802500aa08b4023822b01e606d2007c09d0022006c002804900720e3c19994e1024a003c017866d2cfe04fc00981d51aa6005428d8d8f003a0e8c25b83e70dca4bd40fb830f047a014c0fe857b1725007609f812500ee0a5200ac09d0bf617e417e84c102a5004e00d8011013a0e3c00988250029004e04e8013002b07041394013803600140088039013a003c3368499009259fc01785fb0bf20e3c1c3801303d201a426f866a8027006c02480110a3607fc002866d2cfe04fc1c783b505220ee402c80f5047a035c1a980ec801f1b2c019810901b90016007866d000a304c00d803900260244188401380360124008800529c20e3c1998237001e304c0ad8013002a043c02840158176146a009c16f08862e1a007c01b0092004400294e1071e0ccc11b803908324edc221800f2c0e010c5c3806f1875003e00d8039002201240ea8d530192023c010400582b6006c0248011007206c40e881d3002a003c2f885fb000a061c9db8013001236cc09b8443086a020c03e80e5129e033ca4d967f00de52945d580ed06a604aa009c0fb02b6006c01c81d3002a003c2f88005276e02742fd81d1009200441c0830706161d040fc828d26de19fcb3f8b6d04ba070c01e806d1876060c115843909e206e400980c2800b00541c08004802b006c01c81d303a2012434286db002a0a22007c00f0112029407880ab1f0e38e200ac01b1bce0022007c01b0072074c024801108324edc0ef81751c42003c6d9824b1d36008406b803d01de002c151806112cd003e00d803903a2074c02481df02ea388460493b70832062c0d88011002a092c1c08a2d06161d04367967f007a2eac61d84410162315c00794850195003e00d80fb002229dca03858b001609d44b392e9001d006e2f9801d11b6006c066961700d60dec068401b870a59c40248011003a5b4c46d806b004e084c00d804b0be603dc073401d8056017c00e89512c2d0076020804900be02cc0e581c9036217cc008838b060e019c9b7801d0119010601580490396078c027825116da08dc0b8838b0081013e015815b00222c546ac85f901d6043cb0b93b7078100ae02480112ce2013c0b181c1053a356410785f901d600ac1808004809f017c0278161052e089c0f5807306b614fc5a440738a7e0692027c1cb00be59c42f9838b00e62d540278fbb1f8a3ddc18c80de809f0a0c02780a7041501ce024838b03ae214c42e92a90e8e06a40d5811f06160b3403980a727fe02f2039c1d70396017c024885d0e8e06a408f838b060e17cc02a801d0492257c015c38b00be00ac0c581e303ca012403d85d500ea585c2db812311be58bc52686c100e501ee0c396710022012403d821280eb1d441c5805f0056062c0f186db00921754b0b962f00ea1004526852103f2092a03ac38b00921754b0b805f005607240e581b10be6004413293b500f60284a9892ed00ea0584046cd05015a111a03dc7510716062c0c381e303ca017c0e596710be6004436d8049024a00c4b3f841d09323b14114813f077219ac46f83d504fe1b0417a82cd012e01d600e8c9b0466))) (q (ReplayFast.packedGroup 2 0xdc0c280e306f20b6c06080450002004497b825f000e0e3c0c4818d139e01c42fd800900160ccc275819500f2073c4b4871280171614a7c4009800a01a40234005800600140e580d2800b0014001810107162252002c0032dda4fe41c580648007006c07d80110092001400480912ca6597ca5e8edd04ea) (q (ReplayFast.packedGroup 1 0x1436e8011000e000401b818d031206140718379139e0e3c97b80c1008a01c42fd825f0012002c0078355268e0e640ea81092c2202d2007c003000a) (ReplayFast.packedGroup 0 0x64002800d0006007c00182db024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35356 : (runProg 6 (evenMask 217) (s35356,get4 s35356 0) p35356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h77 h78 h87 h91 h94 h96 h103 h112 h114 h124 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35356 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z6907 u94 94),(R u1 Z4 1)⟩,⟨Z882,(R Z4763 u78 78),Z7635,Z882⟩,⟨(R u68 Z1857 68),Z5338,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),Z6010,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3994 u78 78),Z7077,(R u68 Z170 68)⟩,⟨Z1099,(R (R Z4895 u78 78) u124 124),Z7806,Z1099⟩,⟨(R Z2082 u112 112),(R (R Z5467 u91 91) u114 114),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2939 121),Z6328,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4250 u87 87) u127 127),Z7227,(R u68 Z379 68)⟩,⟨Z1328,(R Z5026 u124 124),Z1328,Z1328⟩,⟨Z2256,(R Z5655 u103 103),Z2256,Z2256⟩,⟨Z3325,(R Z6552 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z592 68),(R Z4540 u103 103),Z7456,(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5200 u87 87),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2634,Z5764,Z2634,Z2634⟩,⟨Z3551,Z6779,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,Z6941,(R u65 Z25 65)⟩,⟨Z938,(R (R Z4796 u78 78) u124 124),Z7660,Z938⟩,⟨Z1924,Z5373,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z6082,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z228,(R (R Z4048 u78 78) u127 127),(R Z7108 u94 94),Z228⟩,⟨Z1134,(R (R Z4926 u87 87) u103 103),Z1134,Z1134⟩,⟨Z2140,(R (R Z5500 u91 91) u124 124),Z2140,Z2140⟩,⟨(R u57 Z2955 57),Z6402,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z447,(R Z4313 u91 91),(R (R Z7253 u46 46) u94 94),Z447⟩,⟨Z1398,(R (R Z5070 u87 87) u124 124),Z1398,Z1398⟩,⟨(R u77 Z2330 77),Z5683,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3384,(R Z6614 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z664,Z4604,Z7499,Z664⟩,⟨Z1706,(R Z5225 u87 87),Z1706,Z1706⟩,⟨Z2669,Z5792,Z2669,Z2669⟩,⟨Z3595,(R Z6802 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,Z6976,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4822 u78 78),Z7699,(R u4 Z986 4)⟩,⟨Z1968,Z5408,Z1968,Z1968⟩,⟨(R Z2885 u64 64),Z6142,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z289,Z4134,(R Z7135 u94 94),Z289⟩,⟨(R u96 Z1219 96),(R Z4952 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2180,(R Z5534 u103 103),Z2180,Z2180⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6458,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z512,(R (R Z4368 u91 91) u127 127),Z7411,Z512⟩,⟨(R Z1473 u13 13),(R Z5100 u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u48 (R u47 Z2408 47) 48),(R (R Z5714 u103 103) u124 124),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3451,(R Z6674 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4691 u114 114) u127 127),(R Z7529 u94 94),(R u47 Z723 47)⟩,⟨(R Z1761 u114 114),(R Z5273 u87 87),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z5835 u124 124),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3644,Z6834,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,Z7022,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z7757 u94 94),(R u53 Z1027 53)⟩,⟨Z2033,(R Z5445 u91 91),Z2033,Z2033⟩,⟨(R u57 Z2920 57),(R Z6220 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4193 u87 87) u91 91),Z7193,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5001 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z5558 u127 127),Z2224,Z2224⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6518 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4420 u127 127),Z7432,(R u4 Z555 4)⟩,⟨Z1553,Z5149,Z1553,Z1553⟩,⟨(R u48 Z2472 48),(R (R Z5741 u103 103) u114 114),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3500,Z6736,Z3500,Z3500⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4727 u124 124) u127 127),Z7582,(R Z779 u32 32)⟩,⟨(R Z1816 u103 103),(R (R (R Z5311 u87 87) u124 124) u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2737 117),Z5923,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3713,Z6869,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3775,Z6911,(R u1 Z9 1)⟩,⟨Z890,(R (R Z4767 u78 78) u127 127),Z7641,Z890⟩,⟨(R u68 Z1863 68),Z5355,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),Z6034,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4020 u78 78),(R Z7085 u94 94),(R u68 Z174 68)⟩,⟨Z1103,(R (R Z4901 u78 78) u124 124),Z7835,Z1103⟩,⟨(R u57 Z2093 57),(R (R Z5478 u91 91) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2943 121),(R Z6336 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4258,Z7233,(R u1 Z395 1)⟩,⟨(R Z1336 u94 94),(R Z5042 u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2266,Z5663,Z2266,Z2266⟩,⟨Z3351,(R Z6561 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u77 Z639 77),(R Z4548 u103 103),Z7462,(R u77 Z639 77)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5210 u87 87) u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2645,(R Z5774 u114 114),Z2645,Z2645⟩,⟨Z3568,(R Z6783 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z6949 u94 94),(R u65 Z29 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4801 u78 78) u91 91),Z7671,(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1945 u46 46),(R Z5381 u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),Z6102,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z249,(R Z4080 u103 103),(R Z7118 u94 94),Z249⟩,⟨Z1151,(R (R Z4931 u87 87) u114 114),Z1151,Z1151⟩,⟨(R Z2158 u46 46),(R (R Z5505 u91 91) u127 127),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2982 121),Z6414,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z461,(R (R Z4328 u91 91) u103 103),(R Z7261 u46 46),Z461⟩,⟨(R Z1415 u32 32),Z5076,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2382,(R (R Z5695 u114 114) u124 124),Z2382,Z2382⟩,⟨Z3412,Z6632,Z3412,Z3412⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4625 u114 114),(R Z7508 u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1724,(R (R Z5234 u87 87) u127 127),Z1724,Z1724⟩,⟨Z2674,(R (R Z5806 u114 114) u127 127),Z2674,Z2674⟩,⟨Z3602,Z6813,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R Z6982 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4839 u78 78),Z7706,(R u68 Z999 68)⟩,⟨Z1972,(R Z5414 u127 127),Z1972,Z1972⟩,⟨(R u128 Z2896 128),(R Z6154 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z303,(R Z4146 u103 103),Z7145,Z303⟩,⟨(R u96 Z1228 96),(R Z4957 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2186,(R (R Z5539 u103 103) u124 124),Z2186,Z2186⟩,⟨(R Z3074 u64 64),Z6474,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z518,Z4382,Z7417,Z518⟩,⟨Z1505,Z5106,Z1505,Z1505⟩,⟨(R u47 Z2412 47),(R Z5720 u103 103),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3458,Z6714,Z3458,Z3458⟩⟩,⟨⟨(R u77 Z733 77),(R Z4705 u127 127),Z7541,(R u77 Z733 77)⟩,⟨Z1765,(R (R Z5282 u87 87) u124 124),Z1765,Z1765⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z5856 u114 114) u127 127),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3671,(R Z6842 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R Z7043 u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R (R Z4867 u78 78) u127 127),Z7771,(R u117 Z1056 117)⟩,⟨(R u48 Z2041 48),(R Z5452 u91 91),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2927 57),Z6302,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4198 u87 87),Z7197,(R u4 Z351 4)⟩,⟨Z1291,(R Z5008 u103 103),Z1291,Z1291⟩,⟨(R Z2236 u111 111),(R Z5565 u127 127),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3183 u46 46),(R Z6534 u94 94),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4502 u124 124),Z7439,(R u4 Z563 4)⟩,⟨Z1567,(R Z5164 u127 127),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5746 u103 103) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,Z6740,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z4731 u127 127),(R Z7591 u94 94),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R Z5317 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z5970,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,Z6886,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,Z6933,(R u1 Z13 1)⟩,⟨Z911,(R (R Z4784 u78 78) u91 91),(R Z7646 u94 94),Z911⟩,⟨(R u53 Z1879 53),(R Z5363 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z6054,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4028 u78 78) u114 114),(R Z7091 u46 46),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1118,(R Z4915 u114 114),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z5483 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z6358,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4274,Z7240,(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),Z5049,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2290 u112 112),(R Z5669 u124 124),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3357,Z6582,Z3357,Z3357⟩⟩,⟨⟨(R u77 Z645 77),Z4559,Z7468,(R u77 Z645 77)⟩,⟨Z1659,(R (R Z5214 u87 87) u91 91),Z1659,Z1659⟩,⟨Z2658,Z5779,Z2658,Z2658⟩,⟨Z3583,Z6788,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,Z6964,(R u65 Z33 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4807 u78 78) u91 91) u114 114),(R Z7683 u46 46),(R (R Z969 u87 87) u91 91)⟩,⟨Z1952,Z5392,Z1952,Z1952⟩,⟨(R u53 Z2822 53),Z6118,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z257,(R Z4117 u127 127),Z7123,Z257⟩,⟨Z1186,(R (R Z4936 u87 87) u127 127),Z1186,Z1186⟩,⟨Z2163,(R Z5521 u103 103),Z2163,Z2163⟩,⟨(R u57 Z3001 57),Z6430,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z476,(R Z4354 u91 91),(R Z7288 u46 46),Z476⟩,⟨(R u96 Z1431 96),Z5084,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z5704 u127 127),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3418,Z6653,Z3418,Z3418⟩⟩,⟨⟨Z705,(R Z4647 u127 127),Z7514,Z705⟩,⟨Z1735,(R (R Z5259 u87 87) u103 103),Z1735,Z1735⟩,⟨Z2680,(R Z5816 u127 127),Z2680,Z2680⟩,⟨Z3620,Z6820,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R Z6995 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4846 u78 78) u124 124),(R Z7733 u94 94),(R u68 Z1008 68)⟩,⟨Z1976,(R (R Z5420 u91 91) u103 103),Z1976,Z1976⟩,⟨(R u128 Z2903 128),Z6182,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4166 u114 114),(R Z7159 u46 46),(R Z329 u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z4963 u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2194 47),Z5543,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6493 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4399 u114 114),Z7423,(R Z540 u91 91)⟩,⟨Z1509,Z5113,Z1509,Z1509⟩,⟨(R u47 Z2417 47),(R (R Z5724 u103 103) u127 127),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3486,Z6719,Z3486,Z3486⟩⟩,⟨⟨(R u77 Z743 77),(R Z4717 u127 127),Z7567,(R u77 Z743 77)⟩,⟨Z1790,(R Z5288 u87 87),Z1790,Z1790⟩,⟨(R u53 Z2725 53),(R Z5865 u127 127),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,Z6850,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3976 u78 78),Z7069,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z4877 u78 78) u114 114),(R Z7783 u46 46),(R u117 Z1069 117)⟩,⟨Z2053,(R (R Z5456 u91 91) u103 103),Z2053,Z2053⟩,⟨(R u121 Z2931 121),(R Z6310 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4214 u87 87),(R Z7205 u94 94),(R u68 Z365 68)⟩,⟨Z1305,Z5013,Z1305,Z1305⟩,⟨(R Z2240 u111 111),(R (R Z5576 u114 114) u127 127),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u47 Z3231 47),(R Z6541 u94 94),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4512 u127 127),(R Z7445 u94 94),(R u68 Z577 68)⟩,⟨Z1571,(R Z5184 u124 124),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,Z6746,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z4747 u78 78),Z7599,(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R (R Z5324 u91 91) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z5986,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3737,Z6892,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z6937,(R u1 Z18 1)⟩,⟨(R Z916 u114 114),(R Z4791 u78 78),Z7654,(R Z916 u114 114)⟩,⟨(R u117 Z1905 117),(R Z5369 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z6066,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4040 u78 78) u124 124),Z7098,(R u65 Z213 65)⟩,⟨Z1125,(R Z4921 u87 87),Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R (R Z5487 u91 91) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),Z6370,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4298,Z7246,(R u65 Z428 65)⟩,⟨Z1347,(R Z5056 u127 127),Z1347,Z1347⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5677 u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3375,Z6602,Z3375,Z3375⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z4579 u124 124),Z7477,(R (R u77 Z649 77) u78 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z5785 u127 127),Z2665,Z2665⟩,⟨Z3589,(R Z6796 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,Z6969,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z7692 u94 94),(R u4 Z978 4)⟩,⟨Z1961,(R Z5403 u114 114),Z1961,Z1961⟩,⟨Z2878,(R Z6130 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R Z276 u78 78),(R Z4122 u87 87),(R Z7129 u94 94),(R Z276 u78 78)⟩,⟨(R Z1204 u32 32),Z4948,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2174,Z5530,Z2174,Z2174⟩,⟨(R u57 Z3012 57),Z6450,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z490,(R Z4364 u91 91),(R Z7401 u94 94),Z490⟩,⟨Z1469,(R Z5088 u91 91),Z1469,Z1469⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z5708 u103 103),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3425,(R Z6660 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z713,(R (R Z4682 u114 114) u124 124),(R Z7522 u94 94),Z713⟩,⟨Z1740,(R (R Z5266 u87 87) u103 103),Z1740,Z1740⟩,⟨Z2690,(R (R Z5827 u114 114) u127 127),Z2690,Z2690⟩,⟨Z3637,Z6827,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3876,Z7002,(R u4 Z143 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4853 u78 78) u103 103) u114 114),(R Z7743 u94 94),(R u68 Z1015 68)⟩,⟨Z1990,(R (R Z5428 u91 91) u124 124),Z1990,Z1990⟩,⟨(R u57 Z2914 57),Z6206,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z334,Z4182,Z7189,Z334⟩,⟨(R u57 Z1250 57),(R Z4978 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,(R Z5550 u127 127),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6506,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,(R Z4412 u124 124),Z7427,Z546⟩,⟨Z1519,(R (R Z5142 u103 103) u114 114),Z1519,Z1519⟩,⟨(R u47 Z2427 47),(R Z5730 u103 103),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3493,Z6726,Z3493,Z3493⟩⟩,⟨⟨(R u48 Z762 48),(R Z4722 u124 124),(R Z7574 u46 46),(R u48 Z762 48)⟩,⟨Z1805,(R (R (R Z5302 u87 87) u114 114) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R Z5871 u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3707,Z6858,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3986 u78 78),Z7073,(R u68 Z166 68)⟩,⟨Z1088,(R (R Z4890 u78 78) u114 114),Z7797,Z1088⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5462 u91 91) u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2935 121),Z6320,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4241 u87 87) u124 124),Z7219,(R u68 Z372 68)⟩,⟨Z1314,Z5019,Z1314,Z1314⟩,⟨Z2245,(R (R Z5585 u124 124) u127 127),Z2245,Z2245⟩,⟨Z3317,(R Z6546 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z586 68),(R Z4533 u103 103),(R (R Z7449 u46 46) u94 94),(R u68 Z586 68)⟩,⟨(R u96 Z1582 96),(R (R Z5191 u124 124) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2582,Z5757,Z2582,Z2582⟩,⟨Z3546,Z6755,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R Z4754 u78 78),Z7618,(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),Z5331,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z5994,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3753,Z6902,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z6908,(R u1 Z5 1)⟩,⟨Z885,(R Z4764 u78 78),Z7637,Z885⟩,⟨(R u68 Z1859 68),(R Z5339 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R Z6014 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3996 u78 78),(R Z7078 u46 46),(R u68 Z171 68)⟩,⟨Z1100,(R (R Z4897 u78 78) u127 127),Z7810,Z1100⟩,⟨(R u57 Z2086 57),(R (R Z5470 u91 91) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),Z6330,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,(R (R Z4251 u87 87) u127 127),(R Z7228 u94 94),Z384⟩,⟨Z1329,(R Z5028 u127 127),Z1329,Z1329⟩,⟨Z2258,(R Z5659 u103 103),Z2258,Z2258⟩,⟨Z3331,(R (R Z6553 u46 46) u94 94),Z3331,Z3331⟩⟩,⟨⟨Z595,(R (R Z4542 u103 103) u124 124),(R Z7457 u46 46),Z595⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5204 u87 87),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2635,(R Z5765 u124 124),Z2635,Z2635⟩,⟨Z3563,Z6780,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R Z6942 u46 46),(R u65 Z26 65)⟩,⟨Z940,(R Z4797 u78 78),Z7661,Z940⟩,⟨Z1928,Z5374,Z1928,Z1928⟩,⟨(R u53 Z2808 53),(R Z6086 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z238,(R Z4056 u87 87),Z7109,Z238⟩,⟨Z1135,(R Z4927 u87 87),Z1135,Z1135⟩,⟨Z2145,(R Z5501 u91 91),Z2145,Z2145⟩,⟨(R u57 Z2956 57),Z6406,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z452,(R Z4314 u91 91),Z7257,Z452⟩,⟨Z1403,(R (R Z5072 u87 87) u127 127),Z1403,Z1403⟩,⟨(R Z2342 u111 111),(R Z5686 u127 127),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3385,(R Z6616 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z666,(R Z4609 u124 124),Z7501,Z666⟩,⟨Z1712,(R (R Z5229 u87 87) u114 114),Z1712,Z1712⟩,⟨Z2670,(R Z5793 u124 124),Z2670,Z2670⟩,⟨Z3596,Z6806,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,Z6977,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z4824 u78 78),Z7700,(R u4 Z987 4)⟩,⟨Z1969,(R Z5409 u124 124),Z1969,Z1969⟩,⟨(R u128 Z2890 128),Z6146,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z290,Z4136,Z7139,Z290⟩,⟨(R u96 Z1222 96),(R Z4954 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2183,(R (R Z5536 u103 103) u114 114),Z2183,Z2183⟩,⟨Z3067,Z6462,Z3067,Z3067⟩⟩,⟨⟨Z514,Z4374,Z7412,Z514⟩,⟨(R u77 Z1485 77),(R (R Z5101 u91 91) u127 127),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R (R Z5716 u103 103) u127 127),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3452,Z6682,Z3452,Z3452⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4692 u114 114) u127 127),Z7533,(R u47 Z724 47)⟩,⟨(R Z1762 u114 114),(R (R Z5274 u87 87) u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2715 u114 114),(R (R Z5836 u124 124) u127 127),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3647,(R Z6835 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R Z7023 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4860 u78 78),(R (R Z7759 u46 46) u94 94),(R u53 Z1032 53)⟩,⟨(R u48 Z2035 48),(R (R Z5448 u91 91) u114 114),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2921 57),Z6226,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4194 u87 87) u91 91),Z7194,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5003 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z5562,Z2225,Z2225⟩,⟨(R Z3180 u64 64),(R Z6520 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4483,(R Z7434 u94 94),(R u4 Z557 4)⟩,⟨Z1564,(R Z5151 u114 114),Z1564,Z1564⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R (R Z5742 u103 103) u114 114) u127 127),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3501,Z6737,Z3501,Z3501⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4728 u124 124) u127 127),(R Z7584 u46 46),(R u96 Z790 96)⟩,⟨Z1818,(R (R Z5312 u87 87) u127 127),Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z5954,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,(R Z6870 u46 46),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3776,Z6912,(R u1 Z10 1)⟩,⟨Z892,(R (R (R Z4773 u78 78) u87 87) u103 103),(R Z7643 u94 94),Z892⟩,⟨(R u68 Z1864 68),Z5359,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z6042,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,(R (R Z4025 u78 78) u114 114),Z7086,Z175⟩,⟨Z1105,(R (R (R Z4902 u78 78) u124 124) u127 127),(R Z7838 u46 46),Z1105⟩,⟨(R u121 Z2112 121),(R Z5479 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2944 121),Z6342,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4266,(R Z7234 u46 46),(R u1 Z396 1)⟩,⟨(R Z1337 u94 94),(R Z5043 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2270,Z5664,Z2270,Z2270⟩,⟨Z3352,(R Z6562 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4550 u103 103) u127 127),Z7463,(R u77 Z640 77)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2647,(R Z5775 u114 114),Z2647,Z2647⟩,⟨Z3570,Z6784,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z6960,(R u65 Z30 65)⟩,⟨(R Z966 u87 87),(R (R (R Z4802 u78 78) u91 91) u103 103),Z7673,(R Z966 u87 87)⟩,⟨(R Z1946 u46 46),Z5382,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2819 53),Z6110,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z250,Z4104,Z7119,Z250⟩,⟨Z1153,(R Z4932 u87 87),Z1153,Z1153⟩,⟨(R Z2159 u46 46),(R (R Z5506 u91 91) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2998 u114 114) u124 124),Z6418,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z462,(R Z4329 u91 91),Z7265,Z462⟩,⟨Z1418,(R Z5077 u103 103),Z1418,Z1418⟩,⟨Z2391,(R (R Z5697 u114 114) u127 127),Z2391,Z2391⟩,⟨Z3413,Z6634,Z3413,Z3413⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4627 u114 114),Z7510,(R (R Z676 u13 13) u46 46)⟩,⟨Z1726,(R (R Z5247 u87 87) u103 103),Z1726,Z1726⟩,⟨Z2675,(R Z5813 u127 127),Z2675,Z2675⟩,⟨Z3603,(R Z6814 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3862,Z6983,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4843 u78 78) u114 114),Z7718,(R u68 Z1002 68)⟩,⟨Z1973,(R Z5415 u124 124),Z1973,Z1973⟩,⟨(R u128 Z2899 128),Z6162,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z306,Z4150,Z7146,Z306⟩,⟨(R Z1231 u87 87),(R Z4958 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2187,(R Z5540 u103 103),Z2187,Z2187⟩,⟨(R Z3075 u64 64),(R Z6478 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z523,Z4390,Z7418,Z523⟩,⟨Z1506,Z5107,Z1506,Z1506⟩,⟨(R u47 Z2414 47),(R Z5721 u103 103),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3470,Z6716,Z3470,Z3470⟩⟩,⟨⟨(R u77 Z734 77),(R Z4706 u127 127),Z7544,(R u77 Z734 77)⟩,⟨Z1787,(R (R Z5284 u87 87) u127 127),Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R (R Z5859 u114 114) u127 127),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3672,(R Z6843 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,Z7044,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4868 u78 78),Z7774,(R u117 Z1058 117)⟩,⟨(R u48 Z2044 48),(R (R Z5453 u91 91) u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2928 57),Z6304,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4199 u87 87),(R Z7198 u46 46),(R u4 Z352 4)⟩,⟨Z1299,(R (R Z5009 u103 103) u124 124),Z1299,Z1299⟩,⟨(R Z2237 u111 111),(R Z5572 u114 114),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 Z3196 128),(R Z6537 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4509 u127 127),(R Z7440 u46 46),(R u4 Z564 4)⟩,⟨Z1568,(R Z5171 u127 127),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5747 u103 103) u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3528,Z6742,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z817 1),(R Z4732 u127 127),(R Z7592 u94 94),(R u1 Z817 1)⟩,⟨(R u4 Z1828 4),(R Z5318 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),Z5974,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3732,Z6888,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,Z6934,(R u1 Z14 1)⟩,⟨(R Z913 u114 114),(R Z4785 u78 78),(R Z7647 u94 94),(R Z913 u114 114)⟩,⟨(R u53 Z1885 53),(R Z5364 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6058,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4032 u78 78),Z7093,(R u65 Z207 65)⟩,⟨Z1121,(R Z4918 u124 124),Z1121,Z1121⟩,⟨(R u121 Z2121 121),(R Z5484 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),(R Z6361 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4282,Z7242,(R u65 Z422 65)⟩,⟨Z1343,(R Z5050 u127 127),Z1343,Z1343⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5671 u127 127),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3359,(R Z6586 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4566 u114 114),Z7469,(R (R u77 Z646 77) u78 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5216 u87 87) u91 91) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z5780 u124 124),Z2660,Z2660⟩,⟨Z3585,(R Z6789 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z6965,(R u65 Z34 65)⟩,⟨Z970,(R (R Z4808 u78 78) u91 91),(R Z7688 u94 94),Z970⟩,⟨Z1954,Z5393,Z1954,Z1954⟩,⟨(R u117 Z2833 117),Z6122,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z264,(R Z4118 u127 127),(R Z7124 u46 46),Z264⟩,⟨Z1189,(R Z4937 u91 91),Z1189,Z1189⟩,⟨Z2166,Z5523,Z2166,Z2166⟩,⟨(R u57 Z3002 57),(R Z6434 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z482,(R Z4356 u91 91),Z7398,Z482⟩,⟨(R u96 Z1432 96),(R Z5085 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z5705 u124 124),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3420,Z6654,Z3420,Z3420⟩⟩,⟨⟨Z710,(R Z4674 u114 114),Z7516,Z710⟩,⟨Z1736,(R (R Z5260 u87 87) u103 103),Z1736,Z1736⟩,⟨Z2681,(R Z5823 u114 114),Z2681,Z2681⟩,⟨Z3632,Z6823,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R Z6996 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4848 u78 78) u127 127),(R Z7735 u94 94),(R u68 Z1010 68)⟩,⟨(R u47 Z1982 47),(R Z5421 u91 91),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2904,(R Z6193 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4174,(R Z7163 u46 46),(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1244 57),(R Z4964 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 Z2196 47),(R Z5545 u114 114),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6494 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4400 u114 114),(R Z7424 u94 94),(R Z543 u91 91)⟩,⟨Z1510,(R Z5114 u127 127),Z1510,Z1510⟩,⟨(R u47 Z2418 47),(R (R Z5726 u103 103) u114 114),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3488,(R Z6721 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u77 Z745 77),(R Z4718 u127 127),(R Z7568 u94 94),(R u77 Z745 77)⟩,⟨Z1793,(R Z5290 u87 87),Z1793,Z1793⟩,⟨(R u53 Z2726 53),(R (R Z5867 u124 124) u127 127),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3691,Z6851,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3978 u78 78),Z7070,(R u68 Z163 68)⟩,⟨(R Z1070 u87 87),(R (R Z4880 u78 78) u124 124),Z7785,(R Z1070 u87 87)⟩,⟨Z2068,(R (R (R Z5458 u91 91) u103 103) u114 114),Z2068,Z2068⟩,⟨(R u121 Z2932 121),(R Z6312 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4222 u87 87),(R Z7211 u46 46),(R u68 Z366 68)⟩,⟨Z1310,(R Z5015 u114 114),Z1310,Z1310⟩,⟨(R Z2241 u111 111),(R Z5580 u127 127),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3233 u64 64),(R Z6542 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4520 u103 103),(R Z7446 u94 94),(R u68 Z580 68)⟩,⟨Z1572,(R Z5186 u127 127),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5752 u103 103) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3536,Z6749,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4750 u78 78) u127 127),Z7600,(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R Z5325 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z5989 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3738,Z6893,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,Z6938,(R u65 Z20 65)⟩,⟨Z917,(R (R Z4793 u78 78) u114 114),Z7655,Z917⟩,⟨(R u117 Z1907 117),(R (R Z5370 u103 103) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),Z6070,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4042 u78 78),Z7101,(R u65 Z214 65)⟩,⟨(R Z1126 u94 94),(R (R Z4922 u87 87) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),(R (R Z5494 u91 91) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2952 57),Z6382,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4302 u124 124),(R Z7248 u94 94),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1349,(R (R Z5058 u87 87) u91 91),Z1349,Z1349⟩,⟨Z2295,(R Z5679 u127 127),Z2295,Z2295⟩,⟨Z3376,Z6606,Z3376,Z3376⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z4586 u127 127),(R Z7479 u46 46),(R (R u77 Z650 77) u78 78)⟩,⟨(R u65 Z1694 65),(R (R Z5220 u87 87) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R (R Z5787 u124 124) u127 127),Z2666,Z2666⟩,⟨Z3591,Z6798,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,Z6971,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R Z4814 u78 78),(R (R Z7693 u46 46) u94 94),(R u4 Z980 4)⟩,⟨Z1963,(R Z5404 u114 114),Z1963,Z1963⟩,⟨(R Z2880 u64 64),(R Z6132 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z277,Z4126,(R Z7131 u94 94),Z277⟩,⟨Z1205,(R Z4949 u124 124),Z1205,Z1205⟩,⟨Z2175,(R Z5531 u127 127),Z2175,Z2175⟩,⟨(R u57 Z3014 57),(R Z6453 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4365 u91 91) u127 127),Z7402,(R Z491 u78 78)⟩,⟨(R Z1470 u13 13),(R Z5090 u91 91),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z5709 u103 103),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3427,Z6666,Z3427,Z3427⟩⟩,⟨⟨(R u47 Z714 47),(R Z4686 u114 114),(R Z7525 u94 94),(R u47 Z714 47)⟩,⟨Z1743,(R (R (R Z5267 u87 87) u103 103) u127 127),Z1743,Z1743⟩,⟨Z2698,Z5830,Z2698,Z2698⟩,⟨Z3639,(R Z6829 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3877,Z7003,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R Z4855 u78 78) u103 103),(R Z7748 u94 94),(R u68 Z1016 68)⟩,⟨(R u47 Z1995 47),(R Z5429 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2916 57),Z6212,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4186 u127 127),Z7190,(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z4993,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z5551,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6510,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4414,Z7428,(R u4 Z548 4)⟩,⟨Z1520,(R (R Z5145 u103 103) u124 124),Z1520,Z1520⟩,⟨(R u48 (R u47 Z2459 47) 48),(R (R Z5731 u103 103) u127 127),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3495,Z6733,Z3495,Z3495⟩⟩,⟨⟨(R u48 Z767 48),(R Z4724 u124 124),Z7576,(R u48 Z767 48)⟩,⟨(R Z1813 u103 103),(R (R Z5306 u87 87) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2732 53),(R (R Z5872 u124 124) u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3708,(R Z6859 u46 46),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3987 u78 78),Z7074,(R u68 Z167 68)⟩,⟨Z1090,(R (R (R Z4891 u78 78) u114 114) u124 124),(R Z7799 u46 46),Z1090⟩,⟨(R Z2079 u103 103),(R (R (R Z5463 u91 91) u103 103) u127 127),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2936 121),Z6322,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4242 u87 87) u124 124),Z7220,(R u68 Z373 68)⟩,⟨Z1316,(R Z5020 u127 127),Z1316,Z1316⟩,⟨(R u48 Z2247 48),(R Z5586 u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3319,(R Z6548 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z587 68),(R Z4537 u103 103),(R Z7451 u94 94),(R u68 Z587 68)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5192 u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2585,(R Z5758 u124 124),Z2585,Z2585⟩,⟨Z3547,Z6758,Z3547,Z3547⟩⟩,⟨⟨Z859,(R Z4756 u78 78),(R Z7619 u46 46),Z859⟩,⟨(R u68 Z1851 68),Z5332,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z5998,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,Z6904,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z6909,(R u1 Z6 1)⟩,⟨Z887,(R (R Z4765 u78 78) u124 124),Z7638,Z887⟩,⟨(R u68 Z1860 68),(R Z5352 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),Z6022,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4008 u78 78) u103 103),Z7080,(R u68 Z172 68)⟩,⟨Z1101,(R (R Z4898 u78 78) u124 124),Z7821,Z1101⟩,⟨(R u57 Z2089 57),(R (R Z5472 u91 91) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),Z6332,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R (R Z4252 u87 87) u127 127),Z7229,Z387⟩,⟨Z1330,Z5034,Z1330,Z1330⟩,⟨(R u48 Z2259 48),(R (R Z5660 u103 103) u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R (R Z6554 u46 46) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4544 u103 103) u124 124),Z7459,(R u77 Z637 77)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5207 u87 87) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2639,Z5766,Z2639,Z2639⟩,⟨Z3564,Z6781,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,Z6944,(R u65 Z27 65)⟩,⟨Z941,(R (R Z4798 u78 78) u127 127),(R Z7663 u46 46),Z941⟩,⟨Z1931,(R Z5376 u114 114),Z1931,Z1931⟩,⟨(R u53 Z2809 53),(R Z6088 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z242,(R Z4062 u91 91),Z7112,Z242⟩,⟨Z1137,(R Z4928 u87 87),Z1137,Z1137⟩,⟨Z2151,(R (R Z5502 u91 91) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2978 121),(R Z6409 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z453,(R Z4316 u91 91),Z7259,Z453⟩,⟨Z1404,(R Z5073 u91 91),Z1404,Z1404⟩,⟨Z2379,(R Z5693 u114 114),Z2379,Z2379⟩,⟨Z3386,Z6622,Z3386,Z3386⟩⟩,⟨⟨Z669,(R Z4612 u124 124),(R Z7502 u94 94),Z669⟩,⟨Z1718,(R (R Z5232 u87 87) u124 124),Z1718,Z1718⟩,⟨Z2671,(R Z5795 u127 127),Z2671,Z2671⟩,⟨Z3599,(R Z6808 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R Z6978 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4825 u78 78) u127 127),(R Z7701 u46 46),(R u4 Z989 4)⟩,⟨Z1970,(R Z5411 u127 127),Z1970,Z1970⟩,⟨(R u128 Z2893 128),Z6148,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z301,Z4142,(R Z7141 u46 46),Z301⟩,⟨(R u96 Z1223 96),(R (R Z4955 u91 91) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2184,(R Z5537 u103 103),Z2184,Z2184⟩,⟨Z3072,Z6470,Z3072,Z3072⟩⟩,⟨⟨Z515,(R Z4378 u103 103),(R Z7413 u94 94),Z515⟩,⟨(R u77 Z1487 77),Z5103,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z5717 u103 103),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3454,(R Z6694 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u47 Z725 47),Z4693,Z7534,(R u47 Z725 47)⟩,⟨(R Z1763 u114 114),(R (R Z5276 u87 87) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z5837 u127 127),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3649,(R Z6839 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3882,Z7038,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R Z4862 u78 78) u114 114),(R (R Z7764 u46 46) u94 94),(R u53 Z1038 53)⟩,⟨(R u48 Z2038 48),(R Z5449 u91 91),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2922 57),Z6294,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4195 u87 87) u91 91),Z7195,(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R Z5004 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2230,(R Z5563 u124 124),Z2230,Z2230⟩,⟨(R (R Z3181 u46 46) u64 64),Z6526,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4490 u114 114),Z7436,(R u4 Z560 4)⟩,⟨Z1565,(R Z5156 u127 127),Z1565,Z1565⟩,⟨Z2507,(R Z5743 u103 103),Z2507,Z2507⟩,⟨Z3503,(R Z6738 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u96 Z792 96),(R Z4729 u127 127),Z7586,(R u96 Z792 96)⟩,⟨(R u4 Z1822 4),(R Z5313 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z5958,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,(R Z6879 u46 46),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R Z6913 u46 46),(R u1 Z11 1)⟩,⟨Z895,(R (R Z4780 u78 78) u87 87),(R Z7644 u94 94),Z895⟩,⟨Z1871,(R Z5360 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2760 53),Z6046,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4026 u78 78) u114 114),Z7087,(R u1 Z176 1)⟩,⟨Z1108,(R (R Z4903 u78 78) u127 127),(R Z7844 u46 46),Z1108⟩,⟨(R u121 Z2115 121),(R (R Z5480 u91 91) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2945 121),Z6350,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4270 u103 103),(R Z7238 u94 94),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z5044 u114 114) u124 124),Z1338,Z1338⟩,⟨Z2272,(R Z5666 u114 114),Z2272,Z2272⟩,⟨Z3353,Z6570,Z3353,Z3353⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4552 u103 103) u127 127),(R Z7464 u46 46),(R u77 Z641 77)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5212 u87 87) u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2648,(R (R Z5776 u114 114) u124 124),Z2648,Z2648⟩,⟨Z3581,Z6785,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R Z6961 u94 94),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z4804 u78 78) u91 91),(R Z7674 u46 46),(R Z967 u91 91)⟩,⟨(R Z1948 u46 46),(R Z5389 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),Z6112,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z251,(R Z4112 u124 124),Z7120,Z251⟩,⟨Z1155,(R (R Z4934 u87 87) u124 124),Z1155,Z1155⟩,⟨(R Z2161 u46 46),(R (R (R Z5507 u91 91) u124 124) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,Z6422,Z2999,Z2999⟩⟩,⟨⟨Z464,(R Z4337 u91 91),(R Z7279 u46 46),Z464⟩,⟨(R Z1419 u32 32),Z5078,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z5699 u124 124),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3415,(R Z6638 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4638 u124 124),(R Z7512 u94 94),(R (R Z677 u13 13) u46 46)⟩,⟨Z1729,(R (R Z5255 u87 87) u124 124),Z1729,Z1729⟩,⟨Z2677,(R Z5814 u124 124),Z2677,Z2677⟩,⟨Z3606,Z6818,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3863,(R Z6988 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4844 u78 78),(R Z7719 u46 46),(R u68 Z1004 68)⟩,⟨Z1974,(R (R Z5416 u124 124) u127 127),Z1974,Z1974⟩,⟨(R u128 Z2900 128),Z6174,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z307,Z4158,Z7152,Z307⟩,⟨Z1235,(R (R Z4960 u91 91) u114 114),Z1235,Z1235⟩,⟨Z2188,(R (R Z5541 u103 103) u127 127),Z2188,Z2188⟩,⟨(R Z3077 u64 64),(R Z6480 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z526,(R Z4397 u114 114),(R Z7419 u46 46),Z526⟩,⟨Z1507,Z5111,Z1507,Z1507⟩,⟨(R u47 Z2415 47),(R (R Z5722 u103 103) u124 124),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3471,Z6717,Z3471,Z3471⟩⟩,⟨⟨Z736,(R Z4707 u127 127),(R Z7553 u46 46),Z736⟩,⟨Z1788,(R (R Z5286 u87 87) u114 114),Z1788,Z1788⟩,⟨(R u53 Z2722 53),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,(R (R Z6844 u46 46) u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R Z7049 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R (R Z4873 u78 78) u124 124),Z7776,(R u117 Z1059 117)⟩,⟨(R u48 Z2045 48),(R (R Z5454 u91 91) u103 103),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2929 57),Z6306,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4206 u87 87),Z7200,(R u4 Z353 4)⟩,⟨Z1300,(R Z5010 u103 103),Z1300,Z1300⟩,⟨(R Z2238 u111 111),(R Z5573 u114 114),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u128 Z3198 128),(R Z6538 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4510 u127 127),Z7442,(R u4 Z566 4)⟩,⟨Z1569,(R (R Z5182 u114 114) u127 127),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5749 u103 103) u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3531,Z6743,Z3531,Z3531⟩⟩,⟨⟨Z833,(R (R Z4736 u78 78) u91 91),(R (R Z7593 u46 46) u94 94),Z833⟩,⟨(R u4 Z1831 4),(R Z5319 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z5978,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3733,Z6889,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,Z6935,(R u1 Z15 1)⟩,⟨(R Z914 u114 114),(R Z4787 u78 78),(R (R Z7648 u46 46) u94 94),(R Z914 u114 114)⟩,⟨(R u53 Z1887 53),(R Z5365 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2782 117),(R Z6061 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4034 u78 78),Z7095,(R u65 Z208 65)⟩,⟨(R Z1123 u94 94),Z4919,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5485 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),(R Z6362 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4290 u114 114),Z7243,(R u77 (R u65 Z424 65) 77)⟩,⟨Z1344,(R Z5053 u127 127),Z1344,Z1344⟩,⟨(R Z2292 u124 124),Z5672,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3372,(R Z6588 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4568 u114 114),Z7474,(R (R u77 Z647 77) u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z5217 u87 87) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z5782 u127 127),Z2661,Z2661⟩,⟨Z3586,Z6791,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z6966,Z35⟩,⟨(R u4 Z973 4),(R (R Z4809 u78 78) u91 91),(R Z7689 u94 94),(R u4 Z973 4)⟩,⟨Z1957,(R Z5394 u124 124),Z1957,Z1957⟩,⟨(R (R (R Z2857 u87 87) u103 103) u127 127),Z6126,(R (R (R Z2857 u87 87) u103 103) u127 127),(R (R (R Z2857 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z270,(R Z4119 u127 127),Z7126,Z270⟩,⟨Z1192,(R Z4941 u103 103),Z1192,Z1192⟩,⟨Z2169,Z5528,Z2169,Z2169⟩,⟨(R u57 Z3003 57),(R Z6436 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4358 u91 91) u124 124),Z7399,(R Z487 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5086,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u48 (R u47 Z2402 47) 48),(R (R Z5706 u124 124) u127 127),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3422,Z6656,Z3422,Z3422⟩⟩,⟨⟨Z711,(R Z4676 u114 114),(R Z7518 u46 46),Z711⟩,⟨Z1738,(R (R (R Z5262 u87 87) u103 103) u114 114),Z1738,Z1738⟩,⟨Z2683,(R Z5824 u114 114),Z2683,Z2683⟩,⟨Z3633,Z6824,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R (R Z6997 u46 46) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4850 u78 78) u103 103),(R (R Z7737 u46 46) u94 94),(R u68 Z1012 68)⟩,⟨Z1984,(R Z5422 u91 91),Z1984,Z1984⟩,⟨(R u128 Z2905 128),(R Z6194 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z4176,(R Z7168 u46 46),(R (R Z332 u87 87) u103 103)⟩,⟨(R u57 Z1245 57),(R (R Z4965 u91 91) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z5547,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6501,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4406,Z7425,(R Z544 u91 91)⟩,⟨Z1517,(R Z5135 u124 124),Z1517,Z1517⟩,⟨(R u47 Z2419 47),(R Z5728 u103 103),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3489,Z6722,Z3489,Z3489⟩⟩,⟨⟨(R Z756 u111 111),(R Z4719 u127 127),Z7569,(R Z756 u111 111)⟩,⟨Z1794,(R (R Z5291 u87 87) u127 127),Z1794,Z1794⟩,⟨(R u53 Z2728 53),(R Z5868 u127 127),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3692,(R Z6852 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3982 u78 78) u87 87),Z7071,(R u68 Z164 68)⟩,⟨Z1076,(R (R Z4882 u78 78) u127 127),(R Z7787 u46 46),Z1076⟩,⟨Z2072,(R (R Z5460 u91 91) u103 103),Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z6314,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4230 u87 87) u114 114),Z7215,(R u68 Z367 68)⟩,⟨Z1311,Z5017,Z1311,Z1311⟩,⟨Z2242,(R Z5583 u127 127),Z2242,Z2242⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6544 u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4522 u103 103),(R Z7447 u94 94),(R u68 Z581 68)⟩,⟨Z1573,(R Z5189 u127 127),Z1573,Z1573⟩,⟨Z2576,(R Z5755 u114 114),Z2576,Z2576⟩,⟨Z3540,Z6751,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z849 65),(R Z4752 u78 78),(R Z7601 u46 46),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),(R (R Z5326 u91 91) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z5990 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3739,Z6895,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z6939,(R u65 Z21 65)⟩,⟨Z926,(R Z4794 u78 78),(R Z7656 u46 46),Z926⟩,⟨(R u117 Z1914 117),(R Z5371 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),Z6074,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4044 u78 78),(R Z7103 u46 46),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1127 u94 94),(R Z4923 u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R (R (R Z5496 u91 91) u114 114) u124 124),Z2136,Z2136⟩,⟨(R u57 Z2953 57),(R Z6386 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4306,(R Z7251 u94 94),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1358,(R Z5059 u87 87),Z1358,Z1358⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z5681 u114 114),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3378,Z6608,Z3378,Z3378⟩⟩,⟨⟨(R u77 Z651 77),(R Z4588 u127 127),(R Z7484 u46 46),(R u77 Z651 77)⟩,⟨(R u65 Z1698 65),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R Z5788 u127 127),Z2667,Z2667⟩,⟨Z3593,Z6800,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,(R Z6972 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4815 u78 78) u103 103),(R Z7695 u94 94),(R u4 Z982 4)⟩,⟨Z1965,(R (R Z5405 u114 114) u124 124),Z1965,Z1965⟩,⟨(R Z2881 u64 64),Z6138,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z279 u78 78),Z4127,(R Z7132 u94 94),(R Z279 u78 78)⟩,⟨(R Z1207 u32 32),Z4950,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2176,(R Z5532 u103 103),Z2176,Z2176⟩,⟨(R u57 Z3015 57),(R Z6454 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4366 u91 91) u127 127),Z7403,(R Z492 u78 78)⟩,⟨(R Z1471 u13 13),(R (R Z5091 u91 91) u103 103),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u48 (R u47 Z2406 47) 48),(R (R Z5711 u103 103) u114 114),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3428,Z6668,Z3428,Z3428⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4689 u114 114) u127 127),(R Z7526 u94 94),(R u47 Z715 47)⟩,⟨Z1749,(R Z5269 u87 87),Z1749,Z1749⟩,⟨Z2699,(R Z5831 u127 127),Z2699,Z2699⟩,⟨Z3641,Z6831,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3878,Z7004,(R u4 Z145 4)⟩,⟨Z1018,(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z7754 u94 94),Z1018⟩,⟨Z2030,(R (R Z5430 u91 91) u127 127),Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z6214,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4188 u127 127),Z7191,(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R Z4996 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z5556 u124 124),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6512,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4416,Z7429,(R u4 Z551 4)⟩,⟨(R Z1521 u32 32),(R Z5146 u103 103),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u48 (R u47 Z2461 47) 48),(R (R Z5739 u103 103) u114 114),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3496,Z6734,Z3496,Z3496⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z4725 u124 124) u127 127),(R Z7578 u94 94),(R u48 Z771 48)⟩,⟨(R Z1814 u103 103),(R (R Z5309 u87 87) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2735 53),Z5895,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3710,Z6861,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3988 u78 78),Z7075,(R u68 Z168 68)⟩,⟨Z1093,(R (R (R Z4893 u78 78) u114 114) u127 127),Z7801,Z1093⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5464 u91 91),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2937 121),Z6324,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4246 u87 87),Z7221,(R u68 Z377 68)⟩,⟨Z1317,Z5021,Z1317,Z1317⟩,⟨(R u48 Z2248 48),(R Z5653 u103 103),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3321,(R Z6549 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z589 68),(R Z4538 u103 103),Z7453,(R u68 Z589 68)⟩,⟨(R u96 Z1637 96),(R (R Z5193 u87 87) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2613,(R Z5760 u127 127),Z2613,Z2613⟩,⟨Z3548,Z6759,Z3548,Z3548⟩⟩,⟨⟨Z864,(R (R Z4757 u78 78) u103 103),(R Z7633 u94 94),Z864⟩,⟨(R u68 Z1853 68),Z5336,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z6002,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3758,Z6905,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z6910,(R u1 Z8 1)⟩,⟨Z888,(R Z4766 u78 78),(R Z7639 u46 46),Z888⟩,⟨(R u68 Z1862 68),Z5353,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),Z6030,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4016 u78 78),Z7083,(R u68 Z173 68)⟩,⟨Z1102,(R (R Z4900 u78 78) u127 127),(R Z7833 u46 46),Z1102⟩,⟨(R u57 Z2091 57),(R Z5473 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2942 121),(R Z6334 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u91 91),Z7232,(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),(R Z5035 u127 127),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u48 Z2261 48),(R (R Z5662 u103 103) u127 127),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,(R (R Z6556 u46 46) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u77 Z638 77),(R Z4546 u103 103),Z7461,(R u77 Z638 77)⟩,⟨(R u96 Z1649 96),(R (R Z5208 u87 87) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2644,(R Z5767 u127 127),Z2644,Z2644⟩,⟨Z3566,Z6782,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,Z6947,(R u65 Z28 65)⟩,⟨Z942,(R (R Z4799 u78 78) u91 91),Z7665,Z942⟩,⟨Z1937,Z5378,Z1937,Z1937⟩,⟨(R u53 Z2810 53),Z6094,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z248,(R Z4064 u91 91),(R Z7114 u46 46),Z248⟩,⟨Z1146,(R Z4929 u87 87),Z1146,Z1146⟩,⟨(R Z2157 u46 46),(R (R Z5503 u91 91) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2979 121),(R Z6410 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z459,(R (R Z4326 u91 91) u103 103),Z7260,Z459⟩,⟨Z1410,Z5074,Z1410,Z1410⟩,⟨Z2380,(R Z5694 u114 114),Z2380,Z2380⟩,⟨Z3388,Z6630,Z3388,Z3388⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R Z4620 u127 127),Z7507,(R (R Z674 u13 13) u46 46)⟩,⟨Z1723,(R Z5233 u87 87),Z1723,Z1723⟩,⟨Z2672,(R (R Z5804 u114 114) u124 124),Z2672,Z2672⟩,⟨Z3601,Z6809,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z6980,Z88⟩,⟨(R u4 Z990 4),(R (R Z4838 u78 78) u103 103),Z7703,(R u4 Z990 4)⟩,⟨Z1971,(R Z5412 u124 124),Z1971,Z1971⟩,⟨(R u128 Z2894 128),Z6150,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z302,Z4144,Z7143,Z302⟩,⟨(R u96 Z1226 96),(R Z4956 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2185,(R Z5538 u103 103),Z2185,Z2185⟩,⟨(R Z3073 u64 64),Z6472,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z517,(R Z4380 u103 103),Z7415,Z517⟩,⟨(R Z1495 u94 94),(R Z5104 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R (R Z5719 u103 103) u114 114),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3456,Z6713,Z3456,Z3456⟩⟩,⟨⟨(R u77 Z732 77),(R Z4698 u124 124),Z7540,(R u77 Z732 77)⟩,⟨(R Z1764 u114 114),(R Z5277 u87 87),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2717 u124 124),(R (R Z5854 u114 114) u124 124),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3651,(R Z6840 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,Z7042,(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R Z4864 u78 78),Z7770,(R u53 Z1043 53)⟩,⟨(R u48 Z2039 48),(R (R Z5451 u91 91) u124 124),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2926 57),Z6298,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4196 u87 87) u91 91),Z7196,(R u4 Z347 4)⟩,⟨Z1288,(R (R Z5006 u103 103) u114 114),Z1288,Z1288⟩,⟨Z2235,Z5564,Z2235,Z2235⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6533 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4498,Z7438,(R u4 Z561 4)⟩,⟨Z1566,Z5157,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5744 u103 103) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,Z6739,Z3505,Z3505⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4730 u127 127),(R Z7588 u94 94),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1825 4),(R (R Z5316 u91 91) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z5962,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,Z6884,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z6915,(R u1 Z12 1)⟩,⟨Z901,(R (R (R Z4783 u78 78) u87 87) u127 127),(R Z7645 u94 94),Z901⟩,⟨(R u53 Z1874 53),(R Z5362 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),Z6050,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4027 u78 78) u114 114),Z7089,(R u65 Z202 65)⟩,⟨Z1114,Z4905,Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z5482 u91 91) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2946,Z6354,Z2946,Z2946⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4272 u103 103),Z7239,(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1339 u94 94),(R (R Z5046 u114 114) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2289 u112 112) u124 124),Z5667,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3355,Z6580,Z3355,Z3355⟩⟩,⟨⟨(R u77 Z644 77),Z4557,Z7466,(R u77 Z644 77)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5213 u87 87) u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2649,(R (R Z5778 u114 114) u127 127),Z2649,Z2649⟩,⟨Z3582,Z6787,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,Z6963,(R u65 Z32 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4805 u78 78) u91 91),Z7676,(R (R Z968 u87 87) u91 91)⟩,⟨(R Z1950 u46 46),(R Z5391 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2821 53),Z6114,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z254,Z4116,Z7122,Z254⟩,⟨Z1182,(R Z4935 u87 87),Z1182,Z1182⟩,⟨(R Z2162 u46 46),(R (R Z5508 u91 91) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3000 57),Z6428,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z466,(R (R Z4346 u91 91) u114 114),(R Z7283 u46 46),Z466⟩,⟨(R Z1420 u32 32),Z5080,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z5701 u127 127),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3417,Z6646,Z3417,Z3417⟩⟩,⟨⟨(R Z678 u46 46),(R Z4645 u127 127),Z7513,(R Z678 u46 46)⟩,⟨Z1734,(R (R Z5257 u87 87) u127 127),Z1734,Z1734⟩,⟨Z2678,(R (R Z5815 u124 124) u127 127),Z2678,Z2678⟩,⟨Z3613,(R Z6819 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,(R Z6992 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4845 u78 78),(R Z7728 u46 46),(R u68 Z1006 68)⟩,⟨Z1975,(R Z5417 u127 127),Z1975,Z1975⟩,⟨(R u128 Z2902 128),Z6176,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z328 u87 87),Z4160,Z7158,(R Z328 u87 87)⟩,⟨(R u57 Z1239 57),(R Z4961 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5542,Z2189,Z2189⟩,⟨(R Z3078 u64 64),Z6486,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z532,(R Z4398 u114 114),Z7421,Z532⟩,⟨Z1508,(R Z5112 u124 124),Z1508,Z1508⟩,⟨(R u47 Z2416 47),(R Z5723 u103 103),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3472,Z6718,Z3472,Z3472⟩⟩,⟨⟨(R u77 Z742 77),(R Z4708 u127 127),(R Z7562 u46 46),(R u77 Z742 77)⟩,⟨Z1789,(R Z5287 u87 87),Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R (R Z5862 u114 114) u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R Z6846 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3907 u87 87),Z7068,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4875 u78 78) u127 127),Z7782,(R u117 Z1067 117)⟩,⟨(R u48 Z2047 48),(R (R Z5455 u91 91) u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2930 121),(R Z6309 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4210 u87 87) u103 103),Z7204,(R u68 Z361 68)⟩,⟨Z1302,(R (R Z5011 u103 103) u127 127),Z1302,Z1302⟩,⟨Z2239,(R (R Z5574 u114 114) u124 124),Z2239,Z2239⟩,⟨(R Z3209 u94 94),(R Z6540 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4511 u127 127),(R Z7444 u94 94),(R u68 Z574 68)⟩,⟨Z1570,Z5183,Z1570,Z1570⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5750 u103 103) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3533,(R Z6744 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4740 u78 78) u103 103),(R Z7595 u94 94),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5323 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z5982,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3735,(R Z6891 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R Z6936 u94 94),(R u1 Z17 1)⟩,⟨(R Z915 u114 114),(R (R Z4788 u78 78) u103 103),(R Z7650 u94 94),(R Z915 u114 114)⟩,⟨(R u117 Z1903 117),(R (R Z5367 u103 103) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),(R Z6062 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4038 u78 78) u124 124),(R Z7097 u94 94),(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1124 u94 94),(R Z4920 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5486 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z6366,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4291 u114 114),(R Z7244 u46 46),(R u65 Z427 65)⟩,⟨Z1346,(R (R Z5055 u124 124) u127 127),Z1346,Z1346⟩,⟨(R (R Z2293 u112 112) u124 124),Z5676,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3373,Z6594,Z3373,Z3373⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z4578 u124 124),(R Z7475 u46 46),(R (R u77 Z648 77) u78 78)⟩,⟨(R u1 Z1668 1),(R (R Z5218 u87 87) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2663,(R Z5783 u124 124),Z2663,Z2663⟩,⟨Z3587,Z6795,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R Z6967 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4811 u78 78) u91 91),(R Z7691 u94 94),(R u4 Z976 4)⟩,⟨Z1959,(R Z5396 u127 127),Z1959,Z1959⟩,⟨Z2859,(R Z6129 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R Z275 u78 78),(R Z4120 u127 127),(R Z7128 u94 94),(R Z275 u78 78)⟩,⟨(R Z1203 u32 32),Z4942,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2173,(R Z5529 u124 124),Z2173,Z2173⟩,⟨(R u57 Z3010 57),Z6442,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4362 u91 91),Z7400,(R Z488 u78 78)⟩,⟨Z1447,(R Z5087 u127 127),Z1447,Z1447⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z5707 u127 127),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3424,(R Z6658 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u47 Z712 47),(R Z4678 u114 114),Z7520,(R u47 Z712 47)⟩,⟨Z1739,(R (R (R Z5265 u87 87) u103 103) u124 124),Z1739,Z1739⟩,⟨Z2684,(R (R Z5825 u114 114) u124 124),Z2684,Z2684⟩,⟨Z3635,(R Z6825 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,Z7001,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4851 u78 78) u103 103),(R Z7739 u94 94),(R u68 Z1013 68)⟩,⟨(R u47 Z1986 47),(R (R Z5425 u91 91) u114 114),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2908,Z6202,Z2908,Z2908⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z4178 u124 124),Z7188,(R (R Z333 u87 87) u103 103)⟩,⟨(R u57 Z1248 57),(R Z4968 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2207 47),(R Z5548 u124 124),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6502,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4410 u124 124),Z7426,(R Z545 u91 91)⟩,⟨Z1518,(R Z5137 u127 127),Z1518,Z1518⟩,⟨(R u47 Z2421 47),(R (R Z5729 u103 103) u124 124),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3491,Z6725,Z3491,Z3491⟩⟩,⟨⟨Z758,(R Z4720 u127 127),Z7573,Z758⟩,⟨Z1799,(R (R (R Z5300 u87 87) u114 114) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R (R Z5870 u124 124) u127 127),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,Z6854,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3984 u78 78) u87 87),(R Z7072 u94 94),(R u68 Z165 68)⟩,⟨Z1087,(R (R Z4889 u78 78) u114 114),Z7789,Z1087⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R (R Z5461 u91 91) u103 103) u124 124),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2934 121),Z6318,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4238 u87 87),(R Z7217 u94 94),(R u68 Z371 68)⟩,⟨Z1313,(R Z5018 u124 124),Z1313,Z1313⟩,⟨(R u48 Z2243 48),(R Z5584 u124 124),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128),(R Z6545 u94 94),(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4530 u103 103) u114 114),(R Z7448 u94 94),(R u68 Z583 68)⟩,⟨(R Z1574 u32 32),(R Z5190 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2581,Z5756,Z2581,Z2581⟩,⟨Z3545,(R Z6754 u94 94),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4753 u78 78) u91 91),Z7610,(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),(R Z5329 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R Z5992 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3741,(R Z6897 u46 46),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,Z6940,(R u65 Z24 65)⟩,⟨Z935,(R Z4795 u78 78),Z7658,Z935⟩,⟨(R u117 Z1917 117),(R (R Z5372 u103 103) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z6078,Z2806,Z2806⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4047 u78 78) u127 127),Z7107,(R u77 (R u65 Z219 65) 77)⟩,⟨(R Z1128 u94 94),(R Z4925 u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2138,(R (R (R Z5498 u91 91) u114 114) u127 127),Z2138,Z2138⟩,⟨(R u57 Z2954 57),Z6394,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,(R Z4310 u127 127),(R Z7252 u94 94),Z440⟩,⟨Z1394,(R Z5065 u87 87),Z1394,Z1394⟩,⟨(R u77 Z2328 77),Z5682,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3382,Z6610,Z3382,Z3382⟩⟩,⟨⟨Z663,(R Z4600 u114 114),(R Z7491 u94 94),Z663⟩,⟨(R u65 Z1700 65),(R (R Z5224 u87 87) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z5790 u114 114),Z2668,Z2668⟩,⟨Z3594,Z6801,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,Z6973,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z4817 u78 78),Z7697,(R u4 Z984 4)⟩,⟨Z1966,(R (R Z5407 u114 114) u127 127),Z1966,Z1966⟩,⟨(R Z2883 u64 64),Z6140,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4130 u91 91),(R (R Z7133 u46 46) u94 94),(R Z280 u78 78)⟩,⟨(R Z1208 u32 32),(R Z4951 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2177,(R Z5533 u103 103),Z2177,Z2177⟩,⟨(R u121 Z3039 121),(R Z6456 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,(R (R Z4367 u91 91) u127 127),(R Z7407 u46 46),Z493⟩,⟨(R Z1472 u13 13),(R (R Z5096 u91 91) u114 114),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z5713 u103 103),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3430,(R Z6673 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z722,(R (R Z4690 u114 114) u127 127),(R (R Z7527 u46 46) u94 94),Z722⟩,⟨Z1760,(R (R Z5271 u87 87) u114 114),Z1760,Z1760⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z5834 u127 127),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3642,Z6833,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R Z7005 u46 46),(R u4 Z152 4)⟩,⟨Z1023,(R (R Z4857 u78 78) u103 103),(R (R Z7755 u46 46) u94 94),Z1023⟩,⟨(R u48 Z2032 48),(R (R Z5443 u91 91) u103 103),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2918 57),(R Z6218 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4190 u87 87),(R Z7192 u94 94),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z4999 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z5557,Z2223,Z2223⟩,⟨Z3158,Z6514,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),(R Z4418 u127 127),(R Z7430 u46 46),(R u4 Z554 4)⟩,⟨(R Z1526 u32 32),(R (R Z5147 u103 103) u127 127),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u48 (R u47 Z2463 47) 48),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3498,Z6735,Z3498,Z3498⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z4726 u124 124) u127 127),Z7579,(R u48 Z773 48)⟩,⟨Z1815,(R (R Z5310 u87 87) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z5914 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3712,(R Z6865 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3992 u78 78) u91 91),Z7076,(R u68 Z169 68)⟩,⟨Z1097,(R Z4894 u78 78),Z7803,Z1097⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5465 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),Z6326,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4248 u87 87),(R Z7223 u46 46),(R u68 Z378 68)⟩,⟨Z1322,Z5024,Z1322,Z1322⟩,⟨(R u48 Z2254 48),(R Z5654 u103 103),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,(R Z6550 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z590 68),(R Z4539 u103 103),Z7455,(R u68 Z590 68)⟩,⟨(R u96 Z1638 96),(R Z5194 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2623,(R Z5762 u114 114),Z2623,Z2623⟩,⟨Z3550,(R Z6760 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z879,(R Z4760 u78 78),Z7634,Z879⟩,⟨(R u68 Z1854 68),(R Z5337 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z6006,Z2753,Z2753⟩,⟨Z3759,Z6906,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35356 ok35356)
