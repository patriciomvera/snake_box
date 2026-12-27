import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s15786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963882476215320652) (lf 90117) (lf 90117)) (node (lf 8120639529) (lf 114359947477072) (lf 8120639529) (lf 8120639529)) (lf 17248690353) (lf 138546787581957)) (node (node (lf 112711552835723) (lf 855771899526365196) (lf 112711552835723) (lf 112711552835723)) (node (lf 5436416071) (lf 882809993186279486) (lf 5436416071) (lf 5436416071)) (lf 3547567) (lf 774706005379743774)) (node (node (lf 12416393367) (lf 936852086116188174) (lf 12416393367) (lf 12416393367)) (lf 1761367) (lf 3211601) (lf 837764096744439852)) (node (node (lf 7046766629) (lf 87970997321750) (lf 7046766629) (lf 7046766629)) (lf 69825364353055) (lf 810734797835190277) (lf 98964503199796))) (node (node (node (lf 1335443) (lf 8456405070) (lf 1335443) (lf 1335443)) (node (lf 103916399665325) (lf 8560118003799113007142) (lf 103916399665325) (lf 103916399665325)) (lf 135256306499762) (lf 12080021532)) (node (node (lf 1140973581) (lf 828739303558807564) (lf 1140973581) (lf 1140973581)) (node (lf 15638077641) (lf 17181409374) (lf 15638077641) (lf 15638077641)) (lf 3277077) (lf 10603888670)) (node (node (lf 156136825397268) (lf 990869989656068110) (lf 156136825397268) (lf 156136825397268)) (lf 1108004270018969750) (lf 3277151) (lf 963869282075574318)) (node (node (lf 3959808043) (lf 855766398881218582) (lf 3959808043) (lf 3959808043)) (lf 123709890896033) (lf 1089582) (lf 13691191372))) (node (node (node (lf 1171591) (lf 1135024762163871830) (lf 1171591) (lf 1171591)) (node (lf 69823216607263) (lf 1153025970023153712) (lf 69823216607263) (lf 69823216607263)) (lf 8121147495) (lf 963872580610506780)) (node (node (lf 10134659219) (lf 720657313769357326) (lf 10134659219) (lf 10134659219)) (node (lf 120960239378628) (lf 1153035867104346182) (lf 120960239378628) (lf 120960239378628)) (lf 3227943) (lf 86869472296990)) (node (node (lf 12819095703) (lf 846773496901402644) (lf 12819095703) (lf 12819095703)) (lf 1008925627905540248) (lf 3285391) (lf 117653516173358)) (node (node (lf 34637904994319) (lf 140749300826160) (lf 34637904994319) (lf 34637904994319)) (lf 128108474179749) (lf 1089656) (lf 125358687682646))) (node (node (node (lf 1384593) (lf 5534689831825006821388) (lf 1384593) (lf 1384593)) (node (lf 97926681115941660810297348) (lf 140750106329144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 14020088513050675347548) (lf 123151745450012)) (node (node (lf 10256777027746147745798) (lf 891800696679612430) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1008921229187940496) (lf 3522875) (lf 9298185920734395400222)) (node (node (lf 125905692565667) (lf 990895282047385620) (lf 125905692565667) (lf 125905692565667)) (lf 68725718556701) (lf 3473789) (lf 117659824472116)) (node (node (lf 31339638464533) (lf 17181409440) (lf 31339638464533) (lf 31339638464533)) (lf 614443) (lf 8053702663) (lf 1032312)))) (node (node (node (node (lf 155659) (lf 1008918473160163404) (lf 155659) (lf 155659)) (node (lf 12416614568) (lf 118757993988184) (lf 12416614568) (lf 12416614568)) (lf 974947) (lf 837756396002066460)) (node (node (lf 918828891447050372) (lf 6789194529629104635916) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 5973286981) (lf 972885284268736580) (lf 5973286981) (lf 5973286981)) (lf 3260681) (lf 86866653462558)) (node (node (lf 14563877013) (lf 140750105985038) (lf 14563877013) (lf 14563877013)) (lf 52232641372183) (lf 3375445) (lf 963864884029276204)) (node (node (lf 11342766245) (lf 1153018271696814102) (lf 11342766245) (lf 11342766245)) (lf 53332690051153) (lf 86870478979102) (lf 117660227125306))) (node (node (node (lf 106501) (lf 117656200593486) (lf 106501) (lf 106501)) (node (lf 103916332548268) (lf 103365233852454) (lf 103916332548268) (lf 103916332548268)) (lf 8121131093) (lf 13690830876)) (node (node (lf 5435957261) (lf 972880883000999948) (lf 5435957261) (lf 5435957261)) (node (lf 51132727140421) (lf 8117504245614475083838) (lf 51132727140421) (lf 51132727140421)) (lf 3227927) (lf 10604036126)) (node (node (lf 1302559) (lf 720658413683654676) (lf 1302559) (lf 1302559)) (lf 66526426882133) (lf 3440993) (lf 14362001454)) (node (node (lf 11068532859376786292772) (lf 8117540252421261557782) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 141302345375905) (lf 8053440517) (lf 14362001486))) (node (node (node (lf 204807) (lf 123153759010912) (lf 204807) (lf 204807)) (node (lf 1564830) (lf 8117540266714912718896) (lf 1564830) (lf 1564830)) (lf 7986798679) (lf 963882476215304220)) (node (node (lf 14161207443) (lf 7010429358823966933006) (lf 14161207443) (lf 14161207443)) (node (lf 44535523106831) (lf 140750776680518) (lf 44535523106831) (lf 44535523106831)) (lf 3375405) (lf 1026907583170641950)) (node (node (lf 88521290481808) (lf 1153018271562596372) (lf 88521290481808) (lf 88521290481808)) (lf 123159866572952) (lf 3375481) (lf 8053751854)) (node (node (lf 3288719401) (lf 936849888300892216) (lf 3288719401) (lf 3288719401)) (lf 134155788124324) (lf 1106046) (lf 125359358771296))) (node (node (node (lf 1646761) (lf 846758103201513484) (lf 1646761) (lf 1646761)) (node (lf 8412634141899923931268) (lf 7674728341350577111096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140754468896956) (lf 117655797940252)) (node (node (lf 963853893275631750) (lf 87970460450830) (lf 963853893275631750) (lf 963853893275631750)) (lf 14430134419) (lf 3522881) (lf 86869875294238)) (node (node (lf 8412490009117514285188) (lf 7969849205141493235732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16980353229) (lf 3383707) (lf 138550545711156)) (node (node (lf 134702591025317) (lf 990896382364319806) (lf 134702591025317) (lf 134702591025317)) (lf 7315693613) (lf 8053751815) (lf 7896125300132025040954)))) (node (node (node (node (lf 548883) (lf 9298167931624653324364) (lf 548883) (lf 548883)) (node (lf 101716906541208) (lf 140752253616220) (lf 101716906541208) (lf 101716906541208)) (lf 679987) (lf 963857187447488540)) (node (node (lf 81605370651179753903570950) (lf 792710506539778060) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 13490512069) (lf 140750777450566) (lf 13490512069) (lf 13490512069)) (lf 3244301) (lf 86869472034846)) (node (node (lf 1302675) (lf 1153025967741452302) (lf 1302675) (lf 1302675)) (lf 119311441748167) (lf 3359063) (lf 94566053740588)) (node (node (lf 11879653541) (lf 828744801116946454) (lf 11879653541) (lf 11879653541)) (lf 1585320401457348696) (lf 86870479274014) (lf 12483231802))) (node (node (node (lf 1155205) (lf 117655797940308) (lf 1155205) (lf 1155205)) (node (lf 1564735) (lf 8560118009296671146032) (lf 1564735) (lf 1564735)) (lf 8389566517) (lf 15033171996)) (node (node (lf 14026940559) (lf 7674701295563557027852) (lf 14026940559) (lf 14026940559)) (node (lf 100344827939109294114947140) (lf 972881979425620030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3391773) (lf 918821191039942686)) (node (node (lf 52231030431759) (lf 103364831641620) (lf 52231030431759) (lf 52231030431759)) (lf 66526426865737) (lf 3375461) (lf 983086)) (node (node (lf 103915728511117) (lf 855775199403425830) (lf 103915728511117) (lf 103915728511117)) (lf 1153045214162190496) (lf 98964099989509) (lf 16912449614))) (node (node (node (lf 79791760605869320014184452) (lf 140751984681048) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 21475344432) (lf 140749300285488) (lf 21475344432) (lf 21475344432)) (lf 13872496543863466033208) (lf 112158642372636)) (node (node (lf 83418980732527781374738436) (lf 6789077437138304417806) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1712209) (lf 140751447769168) (lf 1712209) (lf 1712209)) (lf 3424565) (lf 86869874999326)) (node (node (lf 123156108083344) (lf 7674674278363839266836) (lf 123156108083344) (lf 123156108083344)) (lf 53332555767885) (lf 3473785) (lf 1135024762163740718)) (node (node (lf 11879686289) (lf 1044936279357980728) (lf 11879686289) (lf 11879686289)) (lf 66527500755045) (lf 102262634921989) (lf 15301656676))) (node (node (node (lf 9597722763) (lf 6789077436038792790028) (lf 9597722763) (lf 9597722763)) (node (lf 1630279) (lf 8117504242315940200504) (lf 1630279) (lf 1630279)) (lf 1720444884832141374) (lf 1135030259721961500)) (node (node (lf 1677910037) (lf 7305658328797149446158) (lf 1677910037) (lf 1677910037)) (lf 51133264076869) (lf 3260741) (lf 11543412780)) (node (node (lf 92370185240710) (lf 8117540251321749930004) (lf 92370185240710) (lf 92370185240710)) (lf 69825498701911) (lf 3506559) (lf 918833285667848244)) (node (node (lf 9002857885867424759972) (lf 936856485370658884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2105577) (lf 117655797940231) (lf 963872580610719802)))) (node (node (node (node (lf 1335431) (lf 1135019264740130892) (lf 1335431) (lf 1335431)) (node (lf 11585104751532957909034) (lf 140750106165284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 2007219) (lf 11543085084)) (node (node (lf 79174434898054) (lf 7231952416195958210572) (lf 79174434898054) (lf 79174434898054)) (node (lf 14027399365) (lf 118759873036376) (lf 14027399365) (lf 14027399365)) (lf 3244303) (lf 810734802801426462)) (node (node (lf 1532051) (lf 8117504219226196017166) (lf 1532051) (lf 1532051)) (lf 135804116066455) (lf 3211609) (lf 9298167914032467279916)) (node (node (lf 15637815465) (lf 990895282181603350) (lf 15637815465) (lf 15637815465)) (lf 123709890961617) (lf 94566926303276) (lf 13690896460))) (node (node (node (lf 122887) (lf 8456699988) (lf 122887) (lf 122887)) (node (lf 4228243487) (lf 990895283926433840) (lf 4228243487) (lf 4228243487)) (lf 16980549813) (lf 1032220)) (node (node (lf 11879587985) (lf 882782499087351820) (lf 11879587985) (lf 11879587985)) (node (lf 121510062301381) (lf 140750239809598) (lf 121510062301381) (lf 121510062301381)) (lf 3359007) (lf 918821193858514974)) (node (node (lf 10805829775) (lf 87970863104020) (lf 10805829775) (lf 10805829775)) (lf 103972048137830297449857048) (lf 3457383) (lf 102259816349742)) (node (node (lf 103365905588364) (lf 855780696961564720) (lf 103365905588364) (lf 103365905588364)) (lf 57731139018789) (lf 13691314252) (lf 983124))) (node (node (node (lf 1646727) (lf 6789041407241773760524) (lf 1646727) (lf 1646727)) (node (lf 1613893) (lf 936852088934760504) (lf 1613893) (lf 1613893)) (lf 1007675) (lf 8053702684)) (node (node (lf 98966046916740) (lf 792721504877281294) (lf 98966046916740) (lf 98966046916740)) (lf 101553310987325458780586000) (lf 3391803) (lf 963857189729648670)) (node (node (lf 97867676287139) (lf 1153022669609173012) (lf 97867676287139) (lf 97867676287139)) (lf 53332555702301) (lf 3375485) (lf 138546787581998)) (node (node (lf 12550840499) (lf 114361827065936) (lf 12550840499) (lf 12550840499)) (lf 128108407095464) (lf 112158239719429) (lf 983142))) (node (node (node (lf 42333143965709) (lf 7969669056758351577100) (lf 42333143965709) (lf 42333143965709)) (node (lf 963880284776317062) (lf 990893079400251448) (lf 963880284776317062) (lf 963880284776317062)) (lf 17249050849) (lf 8456699932)) (node (node (lf 5972893717) (lf 7010591488410552565774) (lf 5972893717) (lf 5972893717)) (lf 102762974726248130400632900) (lf 3440973) (lf 11543707692)) (node (node (lf 3825541159) (lf 103364831658006) (lf 3825541159) (lf 3825541159)) (lf 69825498701855) (lf 1105948) (lf 1135006070466052148)) (node (node (lf 9002857885867424645268) (lf 972886381901316166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2105521) (lf 125352379449349) (lf 963872582892437562))))) (node (node (node (node (node (lf 155653) (lf 112157031776332) (lf 155653) (lf 155653)) (node (lf 8120639513) (lf 1044949473497514064) (lf 8120639513) (lf 8120639513)) (lf 140753059315888) (lf 138547391594616)) (node (node (lf 112711552868493) (lf 936836692819181580) (lf 112711552868493) (lf 112711552868493)) (node (lf 5973286983) (lf 936853188714823742) (lf 5973286983) (lf 5973286983)) (lf 3383707) (lf 9297933719155262193694)) (node (node (lf 14563877015) (lf 972880883135217678) (lf 14563877015) (lf 14563877015)) (lf 52232775721031) (lf 3244369) (lf 8265060173910305767468)) (node (node (lf 3825606697) (lf 1044923084547358742) (lf 3825606697) (lf 3825606697)) (lf 12913153249393488019486) (lf 810734803405406238) (lf 112162668904506))) (node (node (node (lf 1597587) (lf 1008923970718318670) (lf 1597587) (lf 1597587)) (node (lf 139100906021045) (lf 1153022670817132582) (lf 139100906021045) (lf 139100906021045)) (lf 2007157) (lf 98961281417244)) (node (node (lf 3288473615) (lf 1153022669072302092) (lf 3288473615) (lf 3288473615)) (node (lf 15638143177) (lf 140753059151976) (lf 15638143177) (lf 15638143177)) (lf 3326229) (lf 117658348077086)) (node (node (lf 156136825397260) (lf 1153042460416114702) (lf 156136825397260) (lf 156136825397260)) (lf 1108003719927611542) (lf 3318163) (lf 12482723886)) (node (node (lf 90067113590792198824411146) (lf 1153025968278323222) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 141302345474209) (lf 1105966) (lf 138552156323916))) (node (node (node (lf 1237127) (lf 1135024762164019286) (lf 1237127) (lf 1237127)) (node (lf 1564858) (lf 1153029268558086192) (lf 1564858) (lf 1564858)) (lf 8121147479) (lf 102262634922012)) (node (node (lf 1220755) (lf 6493920524759159963662) (lf 1220755) (lf 1220755)) (node (lf 120960239378572) (lf 8117540278809540624454) (lf 120960239378572) (lf 120960239378572)) (lf 3260711) (lf 1134993975838097438)) (node (node (lf 855771900802154638) (lf 7010555462912068419604) (lf 855771900802154638) (lf 855771900802154638)) (lf 123159866687640) (lf 3482023) (lf 138546787237934)) (node (node (lf 34637770711055) (lf 103366442352696) (lf 34637770711055) (lf 34637770711055)) (lf 134705543946405) (lf 1106040) (lf 14362280022))) (node (node (node (lf 1646737) (lf 720657313635139596) (lf 1646737) (lf 1646737)) (node (lf 97926681115943860034904068) (lf 8117423177522647384120) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1711436585663037532) (lf 8053751836)) (node (node (lf 118208171548823) (lf 936836692953399310) (lf 118208171548823) (lf 118208171548823)) (lf 5839167571) (lf 3350935) (lf 1026907584915603486)) (node (node (lf 125905692598437) (lf 103364025892884) (lf 125905692598437) (lf 125905692598437)) (lf 68725718491165) (lf 3506557) (lf 123157382692916)) (node (node (lf 11363716797751741530132) (lf 891817190561988670) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 13355992207900459745322) (lf 117656804573268) (lf 16912466044)))) (node (node (node (node (lf 286731) (lf 112158239785036) (lf 286731) (lf 286731)) (node (lf 12416614552) (lf 1044953871544025176) (lf 12416614552) (lf 12416614552)) (lf 974931) (lf 918821190502694940)) (node (node (lf 918828891648401540) (lf 846773496364531724) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 5973352521) (lf 990899682778251332) (lf 5973352521) (lf 5973352521)) (lf 3293449) (lf 86867056115742)) (node (node (lf 12416458905) (lf 7305766415188206534670) (lf 12416458905) (lf 12416458905)) (lf 103367511432038939215151174) (lf 3424597) (lf 94566053691436)) (node (node (lf 11879653543) (lf 846777895082197014) (lf 11879653543) (lf 11879653543)) (lf 53332690018385) (lf 963857187447488517) (lf 123157785346106))) (node (node (node (lf 172037) (lf 123153758814286) (lf 172037) (lf 172037)) (node (lf 138551150198964) (lf 140750106181670) (lf 138551150198964) (lf 138551150198964)) (lf 8121131061) (lf 639004)) (node (node (lf 5436219409) (lf 990895281510514700) (lf 5436219409) (lf 5436219409)) (node (lf 44535388872717) (lf 936853182406590526) (lf 44535388872717) (lf 44535388872717)) (lf 3277079) (lf 10604183582)) (node (node (lf 34636696838159) (lf 846759203250028564) (lf 34636696838159) (lf 34636696838159)) (lf 66526963769431) (lf 3473761) (lf 15033172014)) (node (node (lf 11068532859376786292748) (lf 990874387702579222) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1153045214430691536) (lf 837768495663366196) (lf 15033172046))) (node (node (node (lf 598023) (lf 1135030259856408672) (lf 598023) (lf 598023)) (node (lf 4228325425) (lf 1153040263674527792) (lf 4228325425) (lf 4228325425)) (lf 66527500640313) (lf 1008918473160097820)) (node (node (lf 1728659) (lf 7674512145478718750734) (lf 1728659) (lf 1728659)) (node (lf 52232238784527) (lf 1153049061244076102) (lf 52232238784527) (lf 52232238784527)) (lf 3440941) (lf 86868264386590)) (node (node (lf 123156108132504) (lf 846777894947979284) (lf 123156108132504) (lf 123156108132504)) (lf 1810643) (lf 3408249) (lf 138546787287086)) (node (node (lf 3288719377) (lf 972878685319921720) (lf 3288719377) (lf 3288719377)) (lf 13208400238713586335814) (lf 102263641718842) (lf 15033368672))) (node (node (node (lf 7379454317793767374980) (lf 7010429357724455305228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1026930679425286276) (lf 7969876246530466807864) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140754468700348) (lf 1135024762163740700)) (node (node (lf 963857191877664902) (lf 1044923084010487822) (lf 963857191877664902) (lf 963857191877664902)) (lf 1728707) (lf 3547567) (lf 11543101484)) (node (node (lf 8412526037914533249156) (lf 8117423157731438084116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139103322218701) (lf 3408255) (lf 12080627764)) (node (node (lf 134702591025301) (lf 104464342827070) (lf 134702591025301) (lf 134702591025301)) (lf 8389501005) (lf 9060679764) (lf 918836586618650682)))) (node (node (node (node (lf 1138821) (lf 1135019264605732940) (lf 1138821) (lf 1138821)) (node (lf 11585104751532957909034) (lf 127554087092318) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 111830139851395718072385586) (lf 86869471903772)) (node (node (lf 81605370723237347941498886) (lf 1153018271025725452) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 14027399367) (lf 990906279848018000) (lf 14027399367) (lf 14027399367)) (lf 3260685) (lf 98966650126366)) (node (node (lf 12550660235) (lf 1153029266276384782) (lf 12550660235) (lf 12550660235)) (lf 135804250415303) (lf 3424599) (lf 94566456393772)) (node (node (lf 12416524453) (lf 1153022669743390742) (lf 12416524453) (lf 12416524453)) (lf 1585320401457348688) (lf 810742499852582956) (lf 138550948364346))) (node (node (node (lf 1220741) (lf 1135024762163740756) (lf 1220741) (lf 1220741)) (node (lf 4228341807) (lf 1153022671488221232) (lf 4228341807) (lf 4228341807)) (lf 7852564565) (lf 15301640220)) (node (node (lf 10805715085) (lf 7969849200743446724620) (lf 10805715085) (lf 10805715085)) (node (lf 100344827939109294114947084) (lf 1153040264614051902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3473693) (lf 7896125284738862252062)) (node (node (lf 1288063580368977934) (lf 855771900063236116) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 103971162662587912732344344) (lf 3424613) (lf 16912449582)) (node (node (lf 103915460010125) (lf 972868789715271718) (lf 103915460010125) (lf 103915460010125)) (lf 827491) (lf 98964972961844) (lf 1032270))) (node (node (node (lf 1187975) (lf 140752253116508) (lf 1187975) (lf 1187975)) (node (lf 4765294659) (lf 1153049059767681072) (lf 4765294659) (lf 4765294659)) (lf 13872496542763149099064) (lf 5637783580)) (node (node (lf 83418980840614172431630340) (lf 8117243010447808053262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 53331750412365) (lf 1153049061915164752) (lf 53331750412365) (lf 53331750412365)) (lf 3522869) (lf 8265105202209998159902)) (node (node (lf 2885984291) (lf 7969822183543728963604) (lf 2885984291) (lf 2885984291)) (lf 68725987057749) (lf 3506553) (lf 117656200593454)) (node (node (lf 97318323159184) (lf 140749837697080) (lf 97318323159184) (lf 97318323159184)) (lf 66527500738601) (lf 102263507845178) (lf 15301804132))) (node (node (node (lf 1155211) (lf 846759202713157644) (lf 1155211) (lf 1155211)) (node (lf 56630687948871) (lf 1153035866164822072) (lf 56630687948871) (lf 56630687948871)) (lf 14093884496544902398014) (lf 125352782102556)) (node (node (lf 3825410071) (lf 1153012773601722382) (lf 3825410071) (lf 3825410071)) (lf 51133264076821) (lf 3211591) (lf 117659287601196)) (node (node (lf 11275657350) (lf 140747421237268) (lf 11275657350) (lf 11275657350)) (lf 53332690001951) (lf 3539327) (lf 98961684283444)) (node (node (lf 9002857885867424759956) (lf 972885282389688388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1908945) (lf 117656804851798) (lf 102262635135034)))) (node (node (node (node (lf 1597575) (lf 117653516222542) (lf 1597575) (lf 1597575)) (node (lf 12819341499) (lf 6789194543922755797030) (lf 12819341499) (lf 12819341499)) (lf 2023635) (lf 94563637493788)) (node (node (lf 86871083442310) (lf 7674674273965792755724) (lf 86871083442310) (lf 86871083442310)) (node (lf 14564270277) (lf 140751985410136) (lf 14564270277) (lf 14564270277)) (lf 3260687) (lf 102265185058846)) (node (node (lf 1532043) (lf 1153035863346249742) (lf 1532043) (lf 1532043)) (lf 1108004270019068102) (lf 3227993) (lf 94566456688684)) (node (node (lf 15637881001) (lf 103364160110614) (lf 15637881001) (lf 15637881001)) (lf 141302345474265) (lf 94566053412869) (lf 117661435084876))) (node (node (node (lf 188423) (lf 138546921832532) (lf 188423) (lf 188423)) (node (lf 8523341871) (lf 103365904941104) (lf 8523341871) (lf 8523341871)) (lf 16443547829) (lf 918836583665713180)) (node (node (lf 14027071633) (lf 7969930265536739541004) (lf 14027071633) (lf 14027071633)) (node (lf 114912724033677) (lf 972885277960503364) (lf 114912724033677) (lf 114912724033677)) (lf 3490079) (lf 86867056377886)) (node (node (lf 12819112095) (lf 140748226986004) (lf 12819112095) (lf 12819112095)) (lf 123709622509769) (lf 3309929) (lf 102260219002926)) (node (node (lf 103365704188044) (lf 936845490254381104) (lf 103365704188044) (lf 103365704188044)) (lf 107598678076773038304280644) (lf 1105998) (lf 16912449620))) (node (node (node (lf 1253509) (lf 846754804666581004) (lf 1253509) (lf 1253509)) (node (lf 55531042086981) (lf 972880885953790008) (lf 55531042086981) (lf 55531042086981)) (lf 1711436586065756268) (lf 138546787237916)) (node (node (lf 98966248267908) (lf 828750301896310798) (lf 98966248267908) (lf 98966248267908)) (lf 12396644407632502259728) (lf 3440955) (lf 9298122870339612098590)) (node (node (lf 1351717) (lf 882808890990297108) (lf 1351717) (lf 1351717)) (lf 68725987057693) (lf 3391869) (lf 8456699950)) (node (node (lf 12550824099) (lf 118759873577048) (lf 12550824099) (lf 12550824099)) (lf 893003) (lf 9060384846) (lf 16912449638))) (node (node (node (lf 42334217805837) (lf 8117243009348296425484) (lf 42334217805837) (lf 42334217805837)) (node (lf 109964519030918) (lf 1153042463234687032) (lf 109964519030918) (lf 109964519030918)) (lf 17249042656) (lf 138546921832476)) (node (node (lf 5973155865) (lf 8117396132835138928654) (lf 5973155865) (lf 5973155865)) (lf 102762974726248130400632852) (lf 3457357) (lf 138550008840236)) (node (node (lf 7046766631) (lf 855771900197453846) (lf 7046766631) (lf 7046766631)) (lf 69825364418639) (lf 8053293061) (lf 98964502904884)) (node (node (lf 1515577) (lf 108862389338182) (lf 1515577) (lf 1515577)) (lf 1712305) (lf 125353252028516) (lf 1008908579166224442))))) (node (node (node (node (node (lf 155655) (lf 112158239735884) (lf 155655) (lf 155655)) (node (lf 11511308765289616048152) (lf 140751448309840) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 974965) (lf 8456699909)) (node (node (lf 774698310208405636) (lf 87970326233100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7047028807) (lf 990896384243367998) (lf 7047028807) (lf 7047028807)) (lf 3178761) (lf 774706005782396958)) (node (node (lf 10805780629) (lf 990895281644732430) (lf 10805780629) (lf 10805780629)) (lf 52232775720983) (lf 3260753) (lf 918828890037256236)) (node (node (lf 7046832169) (lf 140748227002390) (lf 7046832169) (lf 7046832169)) (lf 1843297) (lf 10604306462) (lf 12482887738))) (node (node (node (lf 1597603) (lf 117655797940302) (lf 1597603) (lf 1597603)) (node (lf 139100906021037) (lf 936852087726800934) (lf 139100906021037) (lf 139100906021037)) (lf 8389599349) (lf 98964502642716)) (node (node (lf 5435957263) (lf 855787292689154060) (lf 5435957263) (lf 5435957263)) (node (lf 5302231115) (lf 882809986878046270) (lf 5302231115) (lf 5302231115)) (lf 3162391) (lf 123155906297886)) (node (node (lf 1279072873654419468) (lf 140747018584078) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1777753) (lf 3342687) (lf 639022)) (node (node (lf 1417261) (lf 8117459187627968741398) (lf 1417261) (lf 1417261)) (lf 123709622460577) (lf 9060335662) (lf 13691240524))) (node (node (node (lf 1368199) (lf 117656200872022) (lf 1368199) (lf 1368199)) (node (lf 12819316894) (lf 1153030368069730352) (lf 12819316894) (lf 12819316894)) (lf 8523800679) (lf 112155421147164)) (node (node (lf 1237139) (lf 6789068429939049660430) (lf 1237139) (lf 1237139)) (node (lf 120960037978252) (lf 972886377472131142) (lf 120960037978252) (lf 120960037978252)) (lf 3162411) (lf 86869874950174)) (node (node (lf 123705863954585) (lf 7969786154746709934100) (lf 123705863954585) (lf 123705863954585)) (lf 119311374549144) (lf 3424627) (lf 8456355886)) (node (node (lf 1450033) (lf 855785095008075832) (lf 1450033) (lf 1450033)) (lf 134155989721284) (lf 16912539772) (lf 138552827412566))) (node (node (node (lf 1384601) (lf 6493920523659648335884) (lf 1384601) (lf 1384601)) (node (lf 125907571876035) (lf 855785090578890808) (lf 125907571876035) (lf 125907571876035)) (lf 141304224522429) (lf 138546787287068)) (node (node (lf 711652314142883974) (lf 972865489972428814) (lf 711652314142883974) (lf 711652314142883974)) (lf 1761491) (lf 3375425) (lf 86869875146782)) (node (node (lf 125906229502117) (lf 140750106034196) (lf 125906229502117) (lf 125906229502117)) (lf 15101305037) (lf 3539325) (lf 125356405981236)) (node (node (lf 11363716796102272647188) (lf 936853186835775550) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 8389501029) (lf 125351037140999) (lf 918836583800078394)))) (node (node (node (node (lf 548875) (lf 112158642438220) (lf 548875) (lf 548875)) (node (lf 101716906541208) (lf 140751985180760) (lf 101716906541208) (lf 101716906541208)) (lf 974899) (lf 86866653331484)) (node (node (lf 43433863667727) (lf 7010555458514021908492) (lf 43433863667727) (lf 43433863667727)) (node (lf 7047094345) (lf 140750643232836) (lf 7047094345) (lf 7047094345)) (lf 3326217) (lf 963857187447619614)) (node (node (lf 14563942553) (lf 8117423154432903200782) (lf 14563942553) (lf 14563942553)) (lf 103367511432038939215151126) (lf 3490133) (lf 94566456344620)) (node (node (lf 12416524455) (lf 7010591492808599076886) (lf 12416524455) (lf 12416524455)) (lf 53332555800657) (lf 963857190736281630) (lf 125356808634426))) (node (node (node (lf 303109) (lf 138546787582030) (lf 303109) (lf 303109)) (node (lf 138551150198956) (lf 1153025969352065062) (lf 138551150198956) (lf 138551150198956)) (lf 8389566565) (lf 688156)) (node (node (lf 9731956877) (lf 103363489021964) (lf 9731956877) (lf 9731956877)) (node (lf 51132727140365) (lf 1153035866567475262) (lf 51132727140365) (lf 51132727140365)) (lf 3293463) (lf 138549069316126)) (node (node (lf 52228882882575) (lf 7010438369321756573716) (lf 52228882882575) (lf 52228882882575)) (lf 53332287332425) (lf 3490145) (lf 15301640238)) (node (node (lf 11068532857727317475340) (lf 140747555454998) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1013430876934635680) (lf 98961684070405) (lf 15301640270))) (node (node (node (lf 598033) (lf 125352782119012) (lf 598033) (lf 598033)) (node (lf 175926021652528) (lf 990888681353740336) (lf 175926021652528) (lf 175926021652528)) (lf 13872496543863466164312) (lf 1026932871938015260)) (node (node (lf 46732801187861) (lf 1153002877996924942) (lf 46732801187861) (lf 46732801187861)) (node (lf 52232104501263) (lf 972891875030270032) (lf 52232104501263) (lf 52232104501263)) (lf 3457325) (lf 86869472346142)) (node (node (lf 123156108132496) (lf 7010591491709087449108) (lf 123156108132496) (lf 123156108132496)) (lf 1802450) (lf 3424633) (lf 8456405038)) (node (node (lf 11215841098488869093392) (lf 990893083829436472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13208400238163494748198) (lf 102263641767994) (lf 138553498501216))) (node (node (node (lf 1006739467) (lf 7969660049559096819724) (lf 1006739467) (lf 1006739467)) (node (lf 1026932878448541828) (lf 8117450199120411656248) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 139104597278908) (lf 117656200593436)) (node (node (lf 963857191810515078) (lf 140748226936846) (lf 963857191810515078) (lf 963857191810515078)) (lf 1728659) (lf 3195205) (lf 102266124582956)) (node (node (lf 10846892702916925472774) (lf 855765299369590804) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 138553499295948) (lf 3441023) (lf 837768492375031860)) (node (node (lf 134702322458773) (lf 1044939577892864062) (lf 134702322458773) (lf 134702322458773)) (lf 8389500973) (lf 138546787287047) (lf 102260219166778)))) (node (node (node (node (lf 1138823) (lf 1135019264605880396) (lf 1138823) (lf 1138823)) (node (lf 1414197357364863026) (lf 17181179998) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 2023669) (lf 1134993975837704220)) (node (node (lf 81605370723245044590043142) (lf 846777894411108364) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 14564270279) (lf 140751448539216) (lf 14564270279) (lf 14564270279)) (lf 3162383) (lf 810734799982854174)) (node (node (lf 1302667) (lf 8117459183229922230286) (lf 1302667) (lf 1302667)) (lf 119311441649815) (lf 3473751) (lf 963864886311043116)) (node (node (lf 15637749925) (lf 936852086653059094) (lf 15637749925) (lf 15637749925)) (lf 1585320401457315920) (lf 11543814188) (lf 12483280954))) (node (node (node (lf 1351813) (lf 117656200593492) (lf 1351813) (lf 1351813)) (node (lf 4228341791) (lf 936852088397889584) (lf 4228341791) (lf 4228341791)) (lf 7852433461) (lf 983068)) (node (node (lf 11879456909) (lf 855760901323079692) (lf 11879456909) (lf 11879456909)) (node (lf 100344827939107644646129676) (lf 990896377935134782) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3490077) (lf 918821193455861790)) (node (node (lf 1288081174635470870) (lf 972865490375082004) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 103972048106303450790821912) (lf 3457381) (lf 1032238)) (node (node (lf 103365905588388) (lf 1044926383753330726) (lf 103365905588388) (lf 103365905588388)) (lf 843875) (lf 98964099989511) (lf 15033172052))) (node (node (node (lf 1253511) (lf 720654015100207116) (lf 1253511) (lf 1253511)) (node (lf 13356277955) (lf 855787295641944120) (lf 13356277955) (lf 13356277955)) (lf 1024123) (lf 117653516173340)) (node (node (lf 83572884127876) (lf 1153003977508569102) (lf 83572884127876) (lf 83572884127876)) (node (lf 53331750412361) (lf 990910671586295896) (lf 53331750412361) (lf 53331750412361)) (lf 3309881) (lf 8412679154799943008286)) (node (node (lf 11208532131) (lf 8117396136133673811988) (lf 11208532131) (lf 11208532131)) (lf 53332555767837) (lf 3187075) (lf 123153356161070)) (node (node (lf 3959857203) (lf 104466222415934) (lf 3959857203) (lf 3959857203)) (lf 13282196222757233557544) (lf 1135009369605242938) (lf 138553766936676))) (node (node (node (lf 1171595) (lf 7010438364923710062604) (lf 1171595) (lf 1171595)) (node (lf 98530627489893313900199942) (lf 8117540271112959230008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1720444884831944766) (lf 8456552476)) (node (node (lf 5972893719) (lf 7674638246268285353998) (lf 5972893719) (lf 5972893719)) (lf 48933972254741) (lf 3227975) (lf 123156845821996)) (node (node (lf 1384489) (lf 792721505414152214) (lf 1384489) (lf 1384489)) (lf 69825498701903) (lf 8926167047) (lf 963869282075787316)) (node (node (lf 9002839869819446395028) (lf 107762877710404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1908913) (lf 1026943867054456839) (lf 1135009369000935482)))) (node (node (node (node (lf 1335435) (lf 8053751886) (lf 1335435) (lf 1335435)) (node (lf 12685107379) (lf 8560081975002093977638) (lf 12685107379) (lf 12685107379)) (lf 2023603) (lf 94566456066076)) (node (node (lf 86871016292486) (lf 7969822179145682452492) (lf 86871016292486) (lf 86871016292486)) (node (lf 15638012101) (lf 120958896291932) (lf 15638012101) (lf 15638012101)) (lf 3178773) (lf 112160789856286)) (node (node (lf 102265185779850) (lf 972855591146553358) (lf 102265185779850) (lf 102265185779850)) (lf 972895731106496662) (lf 3277145) (lf 837768490630152238)) (node (node (lf 3154485291) (lf 140750106050582) (lf 3154485291) (lf 3154485291)) (lf 123709890961569) (lf 94566926450732) (lf 123158993305676))) (node (node (node (lf 319495) (lf 1008923972731666518) (lf 319495) (lf 319495)) (node (lf 8523341855) (lf 140750106263600) (lf 8523341855) (lf 8523341855)) (lf 2023543) (lf 102259816349724)) (node (node (lf 7674638256168252850316) (lf 972854491634925580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 121510062301325) (lf 140750642462788) (lf 121510062301325) (lf 121510062301325)) (lf 3178789) (lf 963857187447881758)) (node (node (lf 105014166282391) (lf 6493992585651732906004) (lf 105014166282391) (lf 105014166282391)) (lf 123709622509721) (lf 3359083) (lf 963872580610506798)) (node (node (lf 34637904994343) (lf 972874287273410608) (lf 34637904994343) (lf 34637904994343)) (lf 107598678076771388835266596) (lf 1089620) (lf 1032276))) (node (node (node (lf 1384581) (lf 7010402336126691033100) (lf 1384581) (lf 1384581)) (node (lf 97926090784102505085681668) (lf 990895284463304760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1711436586065756252) (lf 8456355868)) (node (node (lf 10256524826167014998022) (lf 103364831592462) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 15101206733) (lf 3473723) (lf 963857190132301854)) (node (node (lf 55528894341157) (lf 936852086518841364) (lf 55528894341157) (lf 55528894341157)) (lf 68725718556749) (lf 3416479) (lf 12080234548)) (node (node (lf 1482805) (lf 120958896832604) (lf 1482805) (lf 1482805)) (lf 892971) (lf 117656804573262) (lf 1032294))) (node (node (node (lf 81000833945388945089052676) (lf 792721504743063564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 963880284776317062) (lf 140749837156408) (lf 963880284776317062) (lf 963880284776317062)) (lf 3416479) (lf 94568603549726)) (node (node (lf 10268893333) (lf 828740403070435342) (lf 10268893333) (lf 10268893333)) (lf 102762974708232082422267924) (lf 3457359) (lf 11543756844)) (node (node (lf 3288670245) (lf 972865490509299734) (lf 3288670245) (lf 3288670245)) (lf 52232641437727) (lf 774706006386376734) (lf 963869284357554228)) (node (node (lf 8120639541) (lf 972891879459455056) (lf 8120639541) (lf 8120639541)) (lf 17248886993) (lf 125352379449351) (lf 102263038083130))))) (node (node (node (node (node (lf 548871) (lf 112158642389068) (lf 548871) (lf 548871)) (node (lf 101716906541208) (lf 990910676015480920) (lf 101716906541208) (lf 101716906541208)) (lf 958515) (lf 10603446300)) (node (node (lf 918813498284261508) (lf 140748226920460) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5436416069) (lf 140750240579646) (lf 5436416069) (lf 5436416069)) (lf 3227913) (lf 10603577374)) (node (node (lf 12416393365) (lf 103363623239694) (lf 12416393365) (lf 12416393365)) (lf 48934106488855) (lf 3342673) (lf 918828890439909420)) (node (node (lf 7046897705) (lf 8117360108436166410262) (lf 7046897705) (lf 7046897705)) (lf 53332690051161) (lf 86870478929950) (lf 12482936890))) (node (node (node (lf 7158066364012550996100) (lf 1135024762163740750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 139100905971885) (lf 972880884745830438) (lf 139100905971885) (lf 139100905971885)) (lf 8121131109) (lf 12482723868)) (node (node (lf 3288473613) (lf 936852085981970444) (lf 3288473613) (lf 3288473613)) (node (lf 1679437) (lf 891817186132803646) (lf 1679437) (lf 1679437)) (lf 3211543) (lf 125354929586206)) (node (node (lf 1279072873654419468) (lf 1153049057485979662) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 53332287348821) (lf 3375457) (lf 688174)) (node (node (lf 24741897609229) (lf 8117504223624242528278) (lf 24741897609229) (lf 24741897609229)) (lf 141302345441441) (lf 117656804573230) (lf 688206))) (node (node (node (lf 1630343) (lf 123153356210272) (lf 1630343) (lf 1630343)) (node (lf 12819316894) (lf 1153035865627951152) (lf 12819316894) (lf 12819316894)) (lf 8523800663) (lf 112155823800348)) (node (node (lf 12013723795) (lf 846758103335731214) (lf 12013723795) (lf 12013723795)) (node (lf 52232238784583) (lf 990900775981645894) (lf 52232238784583) (lf 52232238784583)) (lf 3244331) (lf 963857187447930910)) (node (node (lf 123705863954577) (lf 792714904586289172) (lf 123705863954577) (lf 123705863954577)) (lf 1008925627905540248) (lf 3252619) (lf 117653516222510)) (node (node (lf 3288719405) (lf 891813892027105336) (lf 3288719405) (lf 3288719405)) (lf 134155989721252) (lf 1089662) (lf 14362329174))) (node (node (node (lf 1646745) (lf 6789068428839538032652) (lf 1646745) (lf 1646745)) (node (lf 918844288368394372) (lf 1153025970560024632) (lf 918844288368394372) (lf 918844288368394372)) (lf 140754468896988) (lf 8456405020)) (node (node (lf 7895918115861830975622) (lf 990879888481943566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14430134467) (lf 3408193) (lf 1134993975838441502)) (node (node (lf 6641602578041397330052) (lf 7674701299961603538964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16980386013) (lf 3359103) (lf 12080578612)) (node (node (lf 101716973625493) (lf 972881983854805054) (lf 101716973625493) (lf 101716973625493)) (lf 7315693645) (lf 8053751813) (lf 918836584202731578)))) (node (node (node (node (lf 286739) (lf 963882478497087564) (lf 286739) (lf 286739)) (node (lf 12416516248) (lf 120957017243740) (lf 12416516248) (lf 12416516248)) (lf 811059) (lf 86867055984668)) (node (node (lf 81604190059559036492267526) (lf 7969786150348663422988) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7047159881) (lf 990900782289879110) (lf 7047159881) (lf 7047159881)) (lf 3195149) (lf 1008893184392413214)) (node (node (lf 14564139161) (lf 855762000834707470) (lf 14564139161) (lf 14564139161)) (lf 103367511405016791359471638) (lf 3539285) (lf 963864884029325356)) (node (node (lf 15637749927) (lf 8117396137233185439766) (lf 15637749927) (lf 15637749927)) (lf 12986944728738600517712) (lf 86869471903749) (lf 12483084346))) (node (node (node (lf 565253) (lf 8456699982) (lf 565253) (lf 565253)) (node (lf 138551150149804) (lf 8117396151526836600880) (lf 138551150149804) (lf 138551150149804)) (lf 8389566549) (lf 14362001436)) (node (node (lf 10805715087) (lf 140750105968652) (lf 10805715087) (lf 10805715087)) (node (lf 51132458639373) (lf 8117540274411494113342) (lf 51132458639373) (lf 51132458639373)) (lf 3326231) (lf 10604232734)) (node (node (lf 52231030431767) (lf 828750302298963988) (lf 52231030431767) (lf 52231030431767)) (lf 66526963769429) (lf 3514795) (lf 835630)) (node (node (lf 97318390243469) (lf 828753601639153702) (lf 97318390243469) (lf 97318390243469)) (lf 1153045214430625952) (lf 98961684070407) (lf 983118))) (node (node (node (lf 598057) (lf 118753900347480) (lf 598057) (lf 598057)) (node (lf 21475344440) (lf 1153042462697816112) (lf 21475344440) (lf 21475344440)) (lf 13872496543863466164280) (lf 112158239719452)) (node (node (lf 83417800140907063963435012) (lf 720658413281001486) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12322848423038629232654) (lf 990906273539784784) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3309873) (lf 1134993975838146590)) (node (node (lf 1008894837821472912) (lf 7231952420594004721684) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1810525) (lf 3449251) (lf 117655797940270)) (node (node (lf 11879686313) (lf 101165807943736) (lf 11879686313) (lf 11879686313)) (lf 1908841) (lf 963872583899070522) (lf 15033417824))) (node (node (node (lf 2885787659) (lf 720658413146783756) (lf 2885787659) (lf 2885787659)) (node (lf 1026932878649892996) (lf 1153029269094957112) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1720444884832141406) (lf 123152148201500)) (node (node (lf 1253401) (lf 1153011674090078222) (lf 1253401) (lf 1253401)) (lf 48933972369429) (lf 3227973) (lf 11543363628)) (node (node (lf 92370185240710) (lf 1153025968144105492) (lf 92370185240710) (lf 92370185240710)) (lf 53332690001999) (lf 3473791) (lf 7896044232040197341236)) (node (node (lf 6936804533563976614036) (lf 140750240350270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315497005) (lf 117655797940229) (lf 102262635085882)))) (node (node (node (node (lf 1204359) (lf 112158642733132) (lf 1204359) (lf 1204359)) (node (lf 1414197357364863018) (lf 1153022670682914852) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 2007251) (lf 86869874556956)) (node (node (lf 711647915559436422) (lf 7010591487311040937996) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 15638012103) (lf 990910677894529112) (lf 15638012103) (lf 15638012103)) (lf 3211535) (lf 9297969747952281223198)) (node (node (lf 1532063) (lf 1153030365788028942) (lf 1532063) (lf 1532063)) (lf 118211661586583) (lf 3178841) (lf 963864886713696300)) (node (node (lf 12416589993) (lf 972880883672088598) (lf 12416589993) (lf 12416589993)) (lf 1585320401323098192) (lf 1026915281966759980) (lf 13690847308))) (node (node (node (lf 1613957) (lf 8456552532) (lf 1613957) (lf 1613957)) (node (lf 8523341883) (lf 972880885416919088) (lf 8523341883) (lf 8523341883)) (lf 16980549861) (lf 16912449564)) (node (node (lf 14026940557) (lf 1153025967607234572) (lf 14026940557) (lf 14026940557)) (node (lf 100344827939109294114897932) (lf 1153042463637340222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3522845) (lf 9298077834343338311710)) (node (node (lf 10805829783) (lf 990879888884596756) (lf 10805829783) (lf 10805829783)) (lf 103972048137830297584074776) (lf 3424615) (lf 918836583665713198)) (node (node (lf 96768634421388) (lf 103365905481776) (lf 96768634421388) (lf 96768634421388)) (lf 1876069) (lf 1135006071070359604) (lf 15301640276))) (node (node (node (lf 1384583) (lf 6493893502061884063756) (lf 1384583) (lf 1384583)) (node (lf 14161600707) (lf 882808893406216248) (lf 14161600707) (lf 14161600707)) (lf 1040507) (lf 125351037091868)) (node (node (lf 810731505810817156) (lf 747685508603494414) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 53331750412305) (lf 140751984640088) (lf 53331750412305) (lf 53331750412305)) (lf 3359035) (lf 963857188521689118)) (node (node (lf 12013854883) (lf 828743701605318676) (lf 12013854883) (lf 12013854883)) (lf 68725987057741) (lf 3219847) (lf 138546787434542)) (node (node (lf 3959840787) (lf 107764757299268) (lf 3959840787) (lf 3959840787)) (lf 15638241449) (lf 112159246417996) (lf 15301853284))) (node (node (node (lf 1155085) (lf 7305586270103599759372) (lf 1155085) (lf 1155085)) (node (lf 98531217785703672605851654) (lf 1153040264211398712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 14093884496544902398014) (lf 138546787581980)) (node (node (lf 3825410069) (lf 1153018271159943182) (lf 3825410069) (lf 3825410069)) (lf 51132995510293) (lf 3260743) (lf 125355869110316)) (node (node (lf 3288670247) (lf 828750302433181718) (lf 3288670247) (lf 3288670247)) (lf 53332689936415) (lf 1089564) (lf 98964100251700)) (node (node (lf 9002857884217955877012) (lf 936857584882286662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2105553) (lf 123153356161031) (lf 102263037788218)))) (node (node (node (node (lf 1597579) (lf 138546787287118) (lf 1597579) (lf 1597579)) (node (lf 104466222637234) (lf 1153018272770555942) (lf 104466222637234) (lf 104466222637234)) (lf 1728691) (lf 376860)) (node (node (lf 1187857) (lf 8117396131735627300876) (lf 1187857) (lf 1187857)) (node (lf 14564335817) (lf 140752253845596) (lf 14564335817) (lf 14564335817)) (lf 3195157) (lf 10603839518)) (node (node (lf 51129237020685) (lf 1153040261392826382) (lf 51129237020685) (lf 51129237020685)) (lf 1108004270019068054) (lf 3342681) (lf 98961684070446)) (node (node (lf 3959791659) (lf 8117423158830949711894) (lf 3959791659) (lf 3959791659)) (lf 141302345474257) (lf 1135001673023848492) (lf 125358016593996))) (node (node (node (lf 581639) (lf 117655798071382) (lf 581639) (lf 581639)) (node (lf 69823216705583) (lf 8117423173124600873008) (lf 69823216705583) (lf 69823216705583)) (lf 8523817079) (lf 102260219002908)) (node (node (lf 1543675923) (lf 990868890144440332) (lf 1543675923) (lf 1543675923)) (node (lf 121509793800333) (lf 8117504250012521594950) (lf 121509793800333) (lf 121509793800333)) (lf 3227941) (lf 1008893184392675358)) (node (node (lf 10671546511) (lf 6494001592850987663380) (lf 10671546511) (lf 10671546511)) (lf 123159866687688) (lf 3457387) (lf 5637783598)) (node (node (lf 26941189316623) (lf 96767761432624) (lf 26941189316623) (lf 26941189316623)) (lf 134705812644037) (lf 835589) (lf 123159664394326))) (node (node (node (lf 1253521) (lf 7674485122781442850828) (lf 1253521) (lf 1253521)) (node (lf 97926681079912863791333380) (lf 103366441812024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1711436586065690716) (lf 117653516222492)) (node (node (lf 84023517438318590189256710) (lf 855771899660582926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15101206729) (lf 3506491) (lf 1008893186406088734)) (node (node (lf 88253503491431971867082756) (lf 972880883537870868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 51132995575837) (lf 3441021) (lf 12080283700)) (node (node (lf 31339638579221) (lf 12617777246) (lf 31339638579221) (lf 31339638579221)) (lf 811051) (lf 123154362794062) (lf 16912449656))) (node (node (node (lf 81000834017446539126980612) (lf 103364831576076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1646665) (lf 1153049060304551992) (lf 1646665) (lf 1646665)) (lf 3514795) (lf 7895981169550786134046)) (node (node (lf 10805780631) (lf 1153022669206519822) (lf 10805780631) (lf 10805780631)) (lf 102762974726246480931749908) (lf 3178833) (lf 837764094328520748)) (node (node (lf 3825541157) (lf 990879889018814486) (lf 3825541157) (lf 3825541157)) (lf 69825364418591) (lf 86870478667806) (lf 963869284760207412)) (node (node (lf 66524279119913) (lf 990906277968969808) (lf 66524279119913) (lf 66524279119913)) (lf 17248886961) (lf 8926462054) (lf 112155823816780))))))
set_option maxRecDepth 524288 in
private def p15786 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x149c1c84b6b847a11d25b4c3ed16312d9e58d846e96cb08f423b4b6386560e42275c4eb0a05149e2938adb08dd2d86192844c96bf2c6c58c4b5d8a1a158a5adc25504f12cd658c8b3504290dae1b58466840f041c103497385ea25ca5acc32906152d5e21b84668a9711f42a5409d854a02725aac0c516a70404072444f884e0f442274b4387a215561f3855483e305940f84b3d81c22cc6252848495db10dc572c36708cd2b7e1f584608ad30da4233453d966a085a04ec455034214f203ac0750139157606280e48aaf10a4197844c8aab096c1dd454f834208622a6c3d10899151e194844c85d300fc174448388aa120a28ac3b50a29082e22a820a8a87115c56f454188922cc229dc45915c914ce01d8b4287970ed41e5452f832e2cf2292c45915d9117e22a845e8a23040410340018512000210bc459042d0eee1d983ba819f00ac067415f805a057a12fc02f04bd0976017825c84c300bc130407f805201fa03ec02900f9038601d80e081bf00ec06f40dd80760372069c02b01a5023e01c808e812700e404940918072024204ac039012905b601e816c84c700bc13140d18056034213bc03f04ed09d601f82748963157425845058ad2144225cc569097113c62a084f08987150426144938a82124a24dc541093513de2a0850489eb150427b44ef8a8e13ba260c547098112a62a384a889d7151c27a44d389d6134a25bc4eb096d1436297850c897714bc25d44b58a5e12d21f1c54307c5148e2a7854c89a3153c268450b8a9e142a28fc54f0a65138e27185248a0f138c28f44ed89c6141a267c5230a75131e29184ce898b155c27641a38aaa13140d1448d898e068a028c48d00a1122e2458050890b1214028421988b2086210ac4590429118622a846095c71154571447788ae11da1dec3b307791516021854484af011c12b4b51831605ba58ac04716292c9e0218b26961f06245874171831e05c213dc04704f509e6023827882e701140b94169806a05a2044c0310111021e018808681b300cc06c40d58066035204cc04101310276020809c89f300cc27c40e78086039a074c04301d103b602180ec81d7010c075409b8082026a04bc041012d022e018808a81af00cc06b40e58086039206dc03301b5059e01a816682d700d40b54269806e09a2133c03704cd09b601b826c84d700dc135426f806e09ba5a7c36506990ba605582810acd0b9e17382e9004d2d365a6837b07021b6a5a6c6c303530dfc413415d87d205740d44b4b808e0c725a4c911037e28b2499c10d02a122064408933023e27a2487c90f15560b24553453195b614c2592c42d07ca2c62266c54309992c5e50c896503c2298256ecadd049d117622a845c95cb06845724471962e11c227ec54309f9116e22a8b2508b50c4618884208a6b150c29a44878a8e121c028456785b6159c0284b478a66153c2af45178a2e12962aa84a4967b042c59e4b458a32127e2ab849e968702fc06f454582060392209c54f0a8a104a28dc5470a3512562aa8494968308dc3c9451588920c2c28a83ca891f155c2474b3f821a2cf605c806a967702ec0354b3984b20be219cc33909130144244851c8acf159c2434b378a36159e2a38502897f151c25f453995ba093212bc2e504ae09e222fc3ed08bd144e2a7851289c313ac27044d78a8614e2238c56709ae084e22b8471081a084a59acafb0ab110662348419043d0f361da83cc966711142374b3184e60f2a57cc35907de01ec57c4b2f853a01aa29fc48900a1135629184d487c714fc1f14b2d882e0d32595c2eb004d156e595821e88fb11f42ad447588ae11d2595c41908d92ca604688e88a5b156c2ae84e688ff11fc2964b27818a03b21a1c32706190cfe19f806706850c8622a845e863b0c8420d831c964b2c6c591c457088a11c2590c3eb08c710bc231453d88c20f8c2ac85690a7914de29b856c963f111c1bd846e89f7150c27d42b3854a01ec1594b1d88ae11c258dcb170acd14de2a78536879b09cc1e645158a72150c28a4b1988aa116a237c45708dd2c5e2b48558891315042444b1584aa09ea0b7c04502dd07e601a818902aa05aa0f7c1ef083207e2589c0b902a12c460ec821e9417107420f831a9407280c505828d13f9280e147828b140505c614b8170961f05540b44b0d85220a4c1604001801a000417a825c9617003400082f704b92c260bb8185136905c6022817084fb01140c6806a82e305c4012827c960f042c0a44b05808e0a5c0354b0381660522042c03101092b9e0c48ae6829f042c0a74ae7808a05540b844f981820362265c4cb09f22b9c580c3e105690d0602f834095ff0b8c193830a95fb044408a802695f715a426b4af985a60a941594a81950222941558a8295ef0b4c1c94af5838e0942573c3ef15cd2bce0b281b695e3115c11f81a108ea2bac10b4aef8952151c24c4aed833e085a274c57304a2120624084e889b32b6c293448388be0f74109447388ae11cc24185590416136423e856b08e9082e10a840704152bae2b58ae98aba1362239c45709ae159c10a840d08e52b9e03d81ac95cb0754109438f85a60e3a105c21707ba116a104c20b00ca0822571c42507d6116a570c42b03fa114256fc1c7047609342388add89ca2b6e2b4856690ff01ec43f4ad980f6048a0a6c2e50699052e0a5805f0299) (q (ReplayFast.packedGroup 6 0x2f6e14382f1055203a6074825c96fb0d745be42b1854a0ac25e8c10502912eb61a6841708d92b362b9847482b305840ac4ac5820a2f3a011c01f00460472059c0b3101301cc0424661916a047c4b6464b901219841ae864a90130d8c1b08808923b247456682c915892e4e56d8b1e8a2b09cc1e8851482130a1c12982c702112d160788bd08a3b14fc28e83368be308142f880dc924f0ab408f892380da248a080c0650201248e050807c923f0194030814892270a5403548ef873a04341a448cd821a128a411c139179103a607483328d7f02cc04345fd816602122fbc2550522099a2fac19b00d517c626a84ac8bdb04dc07545e580da028404845b5852a09e2084c30904e9030e06181088027004c00a806a8aeb0abc03e4269878209a227cc1c3011d06260c48c0089d702b404244a3806202cc03544a1846614ea244c22717a91086012816a878700b407a803b051e2eb21dfc0f905e60d5e0688b450665042608480d48683018c1a04317805e0a2429f41b5836a06ec05a8086862b03c405f80dc84fb00d401881ba84d7019c5f14261853609aa07ec0fd17b501261298048842b0af4108c0b71799041e0838bce841b0054029808683f3065c107409980e20262087c10f052a0d220f6c4ab01bd07ae030805f042107a608280da83c3037c28b833280930c0c02440d9818603620c7c0a10a7d06360df81cc831702dc170417186f61afa09ec381104504060308150818f15ac5748214818310ec5c940218076008446a404b89120cca024c28b07160b1c13a84eb05b10086063803f122e030418a891f004205c4466804912260954081843b077e04f4493404982e22334010803f122e030418a891f124a0c04063803d11e60bd42ba80490b5e012c08083b703f223bc0f0820d11fd012e021838b11da246c07f80bb00d609f40c488ff03c223ba024c2f50602001c00280490096077421c80d30bda128425184f10a0e097419982a706ae0e141b6892282e3008401f891701820c5448f80c7007a23cc27c81ed03d610ec47788ff0206244c0b88927031e0f620b8c44b077217f2081c25504d5008601f891701820c5448f89250602031c01e88f300d20a5c149829115ce05bc493891b122623bc010838b0772040417a88cd09f22fa421d83b10be90406003804900960ccc13080e989e21472060c03d11e600fc48b8171124e040c48f810100ce01a414880e91226030446682f50bd2112c10788fe8203040c48f803f122e00f44798171124e062c07480ff01fa040446688ff089617a42f882f505e60c9c48989230bee095413382b90761062e06380230182233409e843b04d6244c17a85e90bca112c1dc88ff03d223ba09ec0c7007a23cc10688ff089617a42da82f503c2244c47783c304d5040e01f891702060a541a240c791da00f4479803f122e04f40118021018e05bc18b806904f104f607f803d11e600fc48b80e901ca0c5c09e8157122205bc0c5818d11ee092c47f4317862e0c642104c0182aa059a0edc1db043d2ffe08b80e48a4f0cbc21f852697fb23a44c0812b13d52fee057809a97f302e449949e5821608422a0c3b50a8126ee4dd89e5049627225fbc05f01c92d7e5af8b1c957b2d7c237497386d211b2177cabd12e62b5a0f1c4d10a46104c0f182ef08a12fd60a2833d07610dae23c836a95cb11e45724bf3833e0862105cae904152fc611e84e916392fbe56d8b1c88c70d4c23140c98192031c2104bed815e04e40a44beb817e034a5f4c10501a90836080818d0419131e08580af165d122e1d1814a839b122c26381cc97cf08ec1198794801f0374007816c97cb042c0a84be380c60542387cbe3065e0cac3874be38e220c9c38a4be18e520cac193874897bf043c1074bdd85ca0c6a2a2c0c50a892f6e06080d497b302cc4994bd7821a0544031834897ab10e42364bd381f202fc18380e097a302fc0684bcf818603525d3cba701a114861c18091093614825e6c073010d2f2e036809100fa125e2478496812701b40494bc980e202b404b421395b62bec10944e789ce13945748adb0425103e22c840907c613742b78212881310242078bc7963a2bac10c4bc5885e0d4c22e4b2f806e2cba5e1c0a31375133e05288d887ab122c26783d4978301845e047818202083a3bdc77b0f0210d441c477b885210ac3bd44e389c612ba173c2e7063d0f2e2228b230a6e0f2a20fc41d083e0c7a5e0c05f041d2efe291856c977b11d426c8392896f12dc2874bbb963611725dcc327019a0b8c17d4bb78166022a5dac0cf1767127c2534bb184a2048c0e2807703712ebe06681e2975b060429f4bab884a11725d4c3e707792e9e24984a0842b075410a4ba5887e11da5d1c52907210c861f58320974310fc5cc4b9f885e1172234c43908d12e761ee8460877b096c1de4b9b82ca07da0f8c43b03e12e662308b1b08ed2e5e21d83c4972b0ca417c4b9382ca0f1a5c8c43108b9121e243849886870b8c1a14b8f820603aa5c6c46513bd2e2e085820e97130c1c5634b8783b207ca5b5c38116d52e1607f80e496b30b8c5ac4b8382ca0f225c0c05f06912dfe29184da96fb0b8c17c4b7b888e0c9c5bcc47716ef13641c84b75843609125b9c1d90841077e285852308260bec0ef845096e30f94216846096cb10fc5b24b6f8ac62db625a81228a4f) (ReplayFast.packedGroup 6 0x8dc3e74473846e11ca229ca9b1546112c53040898dea138c22982f90412022411481170c63052c4e944e388a60be41048089045e104c23286310f3a01ec1af8787113d114e271864b08a610fc2098089044610a433a87030e321eae1f58b5e8ceb138c04482230852192c21f84530ce9192e209808909c6088c08b847b0c95138e3c584130f9e1bd411b879d033e0fbc207c40f0f550e0e27183828c97052c1b6884b0c962842369caef0121150e0fe843f0a8519be0cf83ef081d022633784130236022408b86f5082618c40a5887f0f3919c6325881106be19c2337c78b0dea1f3c209879d048608dc3c38525114a138403d8573164619ba207c2a5081d1a9611d8b1c8c2f082417c8a7a88271f3c21f86170d4a104c17c82090da6089437a85430e551b4e08b845304922952352c7cf08261d8c0f1878a8c2f104c10482f908f629843e786170826082417c847b022e1a9411e821b14cd185e209820905f211ec30b441388261b4c20987cf0f7e114e11e84528f7f104c3df86f5166330643e6c11704911efe3e7843f085219d633a87cc8da710e4111897288271e2c3e782370c62104c3e6836909121bd40cf814d0f7e085c2708573163e1eaa209c237087e10a4571868e82e3115c209413d827a0dfc0b8413d827a1b4a571cbef0ab11a3e1b0845c87bf08f434741e3846e10fc22b81fd03aa0f7c0f1840888270f7c20984098ada2c721efc3df08111a3e11d868e8eff08ec5dd8b1c8ea72a6c54682f512c919d61f68b5e8c3b01b4050807e8c2f08ac530454994ee256417a8a6e8a2b10e42b4450595422424096899c88a7045c352440b817e03c45da43c99662037a185cbc117c90bee21b83c8806f00dc01a83c885f307f43b1419d8852142c291845308a20f3c2058b39078902063f08c230102067416e83650582096421782f90abe15642858afb0c720d845358c01172a1d4a17cc42f08ba0d8431c41ab85c60bea0cecc2301022b8c2ac8afb172a1cd205bc2dd012f0d9416140818f2a308c2178081012e0b741b28c01016e0b0c12c807703560d8422e855f0a1629ac38b819d0ea506ae30f819d0c39025e0408c23085e31042b084cd0c72020e37e873518721e92040cc23085e06ac16e836518020b0412c8081010630540fe83610efe117417183290abe142c17c40839846045c217808306c211742b28481187d020e0d58c01022e308c217830a810306ac16e83650586020408b8083012e3004611842f03b20884282866d0c2e197418582e306520df40fd81f10cea1454339450584420d9416e82c118022d6c611842f06c211745498905151e158c16484b518790c2e609866d0c2e19742a482e30652110c1be8505061609cc33a41ab984606ac6048ae30aca120408b8c3e877b0d741de4ae3885e117457183bd86c219420d5c42f1832088411881bb003e056c0d5836108ba158c2b284b509022ec20d5c42f0ca219cc1ae83eb16e22d1c1de419d87da2da40e3819d03561582620cb6915c61c1a1ddc44d05e20eea261c3290a8e130c17c4c3f980e093a61ec3f90cba06e461dc07702451d6e0fe875a987306740e38c26986f0a3c28e4c3597061f5a1dcc3b904bd30ce12d82b089870f3c12c83c487c70a941f1409d87d602720b6c16d098612aa608c35d06c218ea605cc0b07460e7c5004c0b959e0ea45074bb5976a03725d7c02b005e0bfa5cac2330342085a595c3e90775151e214854695fb10a46084a6b85c62e524c1c1d5175d0b1609d8148816f0b1405b82c08a8f110c2a3489991360aa444c41ab899a06aa0dac05b15f9007e0b2829d003e06d2088cb4f022a044459542fb86520bea0f1c42903c5253e535894f181523ae50988eb025a260a618cae9042d0a765c180c1053a099a617cae90a492e6e21d8b9a985b29c4155889e985712c40914b0783d62c1a614c4b50249309e03d83ef03553096032805f03a5308e23c87e298430fbc1f14c1f92fa04b4472497991ba25e409689de94d7302c17982f714d53076473897f025a283a4a7c94f05e2254a60dc9cf12ee04b446d4c1984422c424bac9bf12ea04b446c47698ed21f7a276c3450759125e24b8092837706d403981ba80a3014427682d8982f018c0338148982b18940fe8678982719e43368c1188860ca42284c0998121f8205bc0b71011303e05c8148981b01cc1614c0b94ea255417a8a6c981307f43b54143808601040a14c078d5e301611c87348ed307f43b44b35887e111c418478780e60222216c787046e1ef2206cb250ab22b6c21683e5166a103458e4c03838a100a02ec43f17de139202dc2eb069900ce01a805d0066016c10781ee82bb071c0ce815c98030b945a74bf386ce11aa5e5c1d517e503a614480e88be303cc2f84b7b86e22dea5e1c28b18012df62178b7c9677010c59d4bad86d22eb2299c0a11795131e0cd84c6889f1104227416b832a05aa14bc29704f509a614e82688127028404944eb814a2f0a267c0ab099d040e078853280e301c4275402180720082056c291020502660568098970710ec5c14b5b85222d6a58ac29116292c3e01a8b0e86af03e41ab4469844e11a21eec3dd178d2f6e1c68bda811702dc04543c180d2018c0e9416b878205aa600c38b05960b625f4c0b510112f8e05d8150926702ec49940278232009a59dc0ff1675))) (q (q (ReplayFast.packedGroup 6 0x108c20b815b06ea007c5a7815f07ca0f840c085610ab22b6c35282a500de045c3c142a5822e30420c0c1170301057e21c81170f26069c1bd84390f8a08dc21c82710fb5056e15284bd022e10ec03b82b7087e057c0ad801f06a61efc3c7415b882e2d3c0ad42a580ee0adc21f84bd09c6156456d8b1d056e10ec03b84bd09c6158429a8413046e045c3c7415f846e103421d415b822e1f920a9c46f164501be27d853507ca0ecc12d82a507c6131c21982b502a6056c1e9806f02be12fc24641818302138c5b8801f06c22d3c31d427180ee10ec1e8843f0846105c20a827087970ca41e543e1846e2d7a1e5c25b09c62d745be43bb968e138a15bc43b056e0f9403b843f08462d7c11d872686370e043d3427187962c8c138856d0636148c5b041a7887601dc28f83bb034e0f8228fc4390e660adc03b843f087610e42118417082a1a9411d856d0a461f6c1e883cb089a151c138832506361f1225ec4390f6111be298841287c310e41f0879288b710fc5b341a7822e069a1ddc43f0a3d069e0d383bb00ee10fc23b8439047a1ab20d3c46f077601dc0d3845b003e10ec21c84230ade15b429a850b0a4612f4326870107a2151c3e247019026210416e836506520b8c59c82c08c9b096c2098a6b108112f62b7853500ee069c22d801f077610ec21c8c010e020eec21c87a288df10e422d83bb08de0d7c31b446f877612f421c8793077610e432687a3069e01dc0d3845b003e0b7421d83bb087e10e421182c104b211bc2b785350eaa2caa326c3bb0872092460c86fa877701dc22d843f08760eec1b0864d08ee1aa611e86068777108c21d807708b60eec21f83e5173208f435443bb87ca10fc1e88b330ade15b42b585350a4611f41dd8b708e17300430544bd80ee10fc21d84bd0a3f2c942ac8adb046e11da25ec077034e116c00f843b087212f428f85230e161f142a3875587a21f6a385cc010f461c0620987da8c87105c20a831a897b08dc2b68ba488b710e43dd83e180ee10ec1f2843f08462af20d3c077087e10ec0d383e1047a193423b43e1856e069c03b843f065e2de41aa8353087218da15bc4390f7506ee21c86ac834f10e435680770a4e1a8203bcbb1087601dc31a835b0fc22dc42ac8adb0f5e0dd459987d8834708ec23a418187ca118a0adc3e1034d02d605a8bcc80ef2ec415b8bc108760f941d981dd0846105c0dd87f30ff6190c1b0868f0ac2159429a848108b6096c21984c70fde06040ad84fb08aa0a941f182b502a601bc03b807b02be1c0425e81b70346071411d825088b72d3c3f541bb8c6a2ec415b843b164a156456d81bb08b6045c366445b96d620720ddc45b054e2ec421d82b7164a158429a843302b606ec2b184b50ab22b6c1b1811715b21a045b5870a88b7116c3d0464d8c9a15aa22dc41717620adc21d83e508462d3c3aa823b08b6211a348c23b047a1a4215bcbc108762ec41f284231072212404087fd0cf20d842308563096a0adc40b82dd06ca1c6e61d82c2856f10ec5d883e510720d8421184610ac213ec29a82a704b610cc0ad81bb0e360adc03d8b0097832ec421d8bbb0fc106ee11081ba896713ec2594bbb846e10325d8c4390fbd02761b1809c973b0d742638b4708c1193623e8b24887710ec3e9843b0c9a1eda426c237163919365dd8b9d0876105c426801f176210fc5e086a50ad611f4271864c97832eec5d8843f173a108c1b0877e88e3068411f8471127121364268bb188761f5a426c43b173a2eec426823b08822ec45ce484d86a6108c426843f0efd19365a7864c8a97152c2714bbb88761cb25dac37916f12ec658e8ba996362f125cac6a515d62e525cec43908761f520d3c1a705692de611e8b788a4f0d4c2934b8183fa17d611e8add174909360fe824c85430a842fa4b6d887e11ba260cb1b09c5003e25484c1001d2d0e036808e836306c45f44b2d854e17da588ca4b12920bd452144cb80f60fbc2654af7810211ea52ac249162124e6217868e8d7f02945e14555888e1afa219c4331751138e21784e2898f10cc2aa4419844a1062215c041098d077e21581de8eaf1d443ab82730e8520461f38810910b283c49c811f1109229614f82e0832b06540f7430f807e00ec18747bf8f7e2dc2408c25b102121fe02f82e08f7f0f443df484b80c62e02408c2d305611efe2a5855688d711e4235479d86e22d8a3c5c37515ed078607a81e082d705540b543e387d60f8a3b1c52308111cae1ba85268e330d1416e829b05811c0e197801e871f0dd41c746bf86f611da33ac3650ce9137e5b684de8ceb0b741d7440f8852103a29ec53d0d1d19c61ee8b5e8c970da40d5cb2d08cd03b621481aa8193032407644c395be2c6c58f421995d211f45ce821888b311640cf84c28c2f0da40a644c3854a3082209c4291685103e17184c287d301cc35f42b780f6096c1f4853509f613342aa82b7184e0f3c1688c0287bf08fc0d08bc686db0d845c842f986522aca044c38108dd007e00f82f904120db42078089022e08941248a5507be301a1b6c47b003e104c1b686710c2d103e207878a89c70d7456f440f881e078c3e7440f8ec6007e0448b310f16192c044841309c6089c3e7879d003e1f241f3872b0342103a325c0890826192c338836d044211ec54f464b8f16104c1b6847b0ce2138c1218ab689c7) (ReplayFast.packedGroup 6 0x286c0bd8a30830f05e40c38183143911ae5118177146511760bd8187135d10d64da817913a1104e309807b0d0100260df800883db0b340f643d385060f4a203c281058e07b21e9c2cd07a5101622082cb058e245a1f7c4470c5d07960f285468543042c05d82a087a702840f642a985520a1c05482d90a061404277848f161615d21d9c0f901f624ba1c7c2bf179905560aa8b5086e7075421883b282af055c0b7436b876a1f7219bc37706e620a217fc13d0d8a1b7c1b786dc827b04f41bc837506e21af210bc399114907962b8847f0f1506b60d0823f042d067e571893882db10a4246415d8a162e8a063c237018e2c72047c0f5066e145c264400f86ea0e3a005c355097900260bb800f0932023c004800b02d902561658094824b08fc23b407380e60472019c237163a15ac574847d08ba101c241402d805a00a4017802b0af600cc2ec8c010bde179c2178361024a12dc17f40338bce0d8c1f58029005610bc2308c290ac500b62f385bf0c0218141b383d30b3605742ec846b07de00a401681e50ba2067c11b803303590796016802f0056088c2d8857b086a0d7c20984ca82bb1814222836718022eb42f781e50ba2088c08b85b10b1e08f41bf847708f215bc5ab85a9099a05742fc41e583ca16c4037836a87a71814222860506ce11ac24485b1086a00b401582250ba208dc0ea83d287c305140a3806a87bb2e4c28441e5833e0754014802d00560f8411b84dd09b6133426881ad03ca10141ee44138a1613445d7841103c9000e0048003014a121c04840318062104a088c031022106d601881b48aab00c459d40278062009a173c03105cd14be018852e8a6f00c4582406b806201aa20dc731047e1e421e6c3cd0a6e1552064c41b082e0322227c28b089d0f9e1f38c32803f007c3da459d86aa16722dec42914d516de21a8982819f03c406745b381422d0a2d5c06f170d16860378b7283e701bc0f9457780620a8c0cc8b3e819f02fc06741ed825a03c405f83090aee07b2227c38b089d167e4f78a15026223b21d9c4470765167621a8bb88b33011c0208a0111d20b244fd438d871a280212bcb4f161a095a2cac0c517ee026a0fac06f03e90a8601882a08b270e6c23d4577893613d4048800d04e9150e01480a1090914e607a8387009514d6015802910c513a64f7824b13a5139e144825c899303d406f444f81f20c1409685350a2e040a1efc8c3127e070c4a1427d819a0d541978970838b11944e640318062171a01bc1d507bd00ce10984c88063168411d8031006610fc01ac6a5038e13a2019c0350b4200c411d8577006e1a942b58ae90c0616cc01982230a4a174a01ac0310b42150c01a8037888a17fa01ac5a10062150c2bb86a50ade13340ae8603006e17ea018c03104fa00c42bb85a1006616542c9859d087e07f4352856d0a46113c2cc40318aee139c2cf86030b4215dc0188035087e16ac2ea8221036e16dc11d86a5038a07f429c45ab887e2e542d0454b83422c74618856a89cf152c2de82250b4217040e284e70ba616ac21f81fd047614e458e44e7838a16840d0823f09ce09422e0c031006a06da2dec59d0b4208ec2a58593087e07f42cbcadd0d4915de2de842f0b4208ec2e0843f163a15ac23e868f0aed16562cf80370b2d0e461ac83908a97089c2ca44d980762cf21c7c38f09b22db22a3c37516d910de2a58546806f10dc01b473396362e7a393c70b0b1a0dec2c3470b86fe0e042ee418f805200e40c7416d82da0372380caef06291ace0cd8b2e8ce30a2c16c8b3706650bfe17182fe82a301540a8464d874a24ca2f6c0ff0bd9022e15e808a8a9b04145f1453586661c0c19b42c582160b12299c0bf01e20382298c21b045914b6296838508f514b63e7851f81021ef2272c21b045502160858b128027004c04244df810220ea263c39d029512ce259893a897f10943bf44bd803e1f2a259c11f110d1236381845088df27a423289d488c72b3c49082c9158d112648d82cd158111065688ac90592249221dc05500b20d1a21cc4410a9907c611d81f0886710bc3bf4423855a0b2c2994413808e244a206c07b09be1492204c35110210f8e545896105ea2a5a1f0c23717950f4e0f284d108110f3622483cc82e30b8c223817083ef08dc23a41f195ea09c4272840517dd064e03781f703e6064c5c54107844207645cd810703e10eee11d8476876708dc33843538e0621241938844856f28dc2328a48854b257c17b8a8884e32da42968af480df01bc13841bb95b21c4a0c0c2dd00ef0d94160406f854a01dc00f8703030210ec1f284630376108c2af8523089a110403787dc854b01bc21c87e3082e2d3c15242b58776131a152c43b07ca06ec0378423173a1e92138c06f0f7906ee03b843b00de0f443ee41a788862d620c0c06f08721f8a0afc13917f501be037823d02be01dc0d38417056e01bc1bc801f169e0e041bf880104e2200a0afc077087e0adc28f84e30ab22b6c037823d1639056e2598ad880df01bc0ad81ba80df10ec5dd843b00ee056c21f841700de057c5b8855915b61a94344415f869e0d32037c15b056e069c03b841706ea0dec00f8b4f00de0d841ae870b0d6501be0d3841700ee0adc1ba801f169e056c21f8457087607745b885610ab22b6c352806f0d39056e03b82b7034e10fc22b843b03ba)) (q (ReplayFast.packedGroup 6 0x1ff42ce81fd0899031e3bd80c710721d340fe844308a22dfc25040c78b3a14242878afb09a612843ad85b6806f045c01b80c7024a07243b787210a9610fc3be41c9824a1c14223837108ee15c423f8b7b16c61dda063c037018e069e1ba83710ee9031e063876f15e21c82063c12507260d540634125847608dc38e40c7888e04a438f823b0b2e0eec2b6856b0ae215cc2898ae908fe120412881cb03921ddc1958203072a1db42d785ad0ee6180c16a841103ae14fc18684ab01b900de08b803706e2069c0638719088a20fa01bc037024a151a300c84913bd151e30081fd087e151c2cb835903ca1d022a3c7e9100208dc56e85468c03203c1ac880f0ff2209413ec2370c0100de08b827d06e200da13ec125006d069e3fc81a70e5100de1b48385067e036401b871b04fa08dc3fc472983fa165c39e40378fe21d1c59a8036824b05742238729024a165c0fe87f28e531cec5f086bd0e9100d611d80348e370da41aa80cd01b21ca21c9c36906e2111c23b856b0ae212c423f839305a21c6a0aec35502b91ca649b813b12d505762ce832702b91a061ac83550ffd153e19387ea847f08fc340854e8e331fe401b874e8e0b0d541ac87708dff0d541ac880c8ceb0d541ad8779006e1fd2330c661156917364ab88a1023e29e22a9c813128d14f64f1824b138d0b065ad82c08a77020441a450d81021d321e6c2dd05850b3e22f8bab06421c1204cc117013106fe13983cd037e0b3a270c081101913060408820889b14342a98afc81330264219c2eb003d0dae23c846685d70d9c23c81aa818f10fc0634261916e2adc08f896e8467109422641ad84761c8a0d3c43f088e1fe204ec3610f31026600f80990f2602643f1809d0ea2210c0b0c43f1729027604e837b163e15b42b5851315d206b43a587590eae069a04ec82d104e1d0c2218b94813302740b0879501321e220b0c09d0f2a05841b18789088e08ca0b0c7e9088e0daa088c4c1163d02660c08b4f06ca095c16e841705d60b0c04c843306c21cec3f685cd047607c41bd8111080a243c37f813b075a0fc41308161078d10ce223843306f6118a219c73908661fb21b5c7370c0a1f9a119c3210ab22b6c58f86a50e71084e5b6820b96362eaa0d0c4470065027604e87290342082c4228233084a14f441a420b847e06b42708573041611c4418420b887e2c7204ec8630426082c434809d0a760d9416e86750756051438c409d813a0daa29dc1a1102e14ec406420b8342082c41788210a771094119853c86d720e429d8836813b10bc1b5809c84271cfc109886910aa1ef239fc73f108e2bdc3a6473f8e8a111c11b819f0e7d21a61bd8af08427082c42a882084170684223823f163a084c2b585590415218e39288470e6921562388080909307a44b1484786f611ca420c3050606269241eca9b133a0c14550453b884a0ed404e4125847e049429d482b971a221228bc0390a2d20a64838a5f133628ec2df8a289027224408f8a4c865f206c1978824902305e40c18a1e900707f435547fb946a2a0c1258a588fdf00ac01488688fd72074195881a8dbf1b7c50647e581ea03e449646df942a0e2c502459b93aa166c4e143e3817e0782152c2a507c516a609e883d0dbe0df441544218b5227a2152c2a505e20bcc4ad406984de09b403484208fbb0c9c33447bf8f7e198a3e2c32f0f7f0cac32f40098f7e26f447289cb12fa00244d947bf937a028c47242fd865e10a417e4763884a2e821c6c38d0ec51e9e1a8832f001d0d4e1a9883506560c9c41c475d8eba28423c8c47b15411d8e5038a0f071627fa1c6c76307191e3e033887e871b0e34504475d8eba28523b1c387071227f23aec38714191a163628af90d091d561ba8b770a8d165e11d85968e630fdc16146bd887e08dc3b18ae08d6307f43ae468f8ad611d2340c4e11599074611e89ea839f073c0e8806a8c0b0d8421946038466153a300c2d31779049657581248bff0b2c16388e08bf72d240de81c111e517e6097813111a917be094814a866f0de419b4095814a025212bc36504ad150e01c85428b2b03c45f5413f827e165229cc03b0a71007e00f87ca89d313a44e045e790de047c49445d990aa047c46045c78b8e1adc1af86ce8b832ae453e824b14a1106e20d87e08aeb15d44e7444991320ab41578a68816302c404d44418b822afa202c405089211022eac0a5015623da259c4b31421174e4c28a15025a23b22bdc57b0135174605380a9148d134608b822a8907120c26845c786c60d8435845c1859a24622dfc0a3001116c6527894905ee290a2d4c97f0256239a004c0f30011055e573815703e9166e12589b68af7018c02f834483df07bc24e4575937e092c4f544cb8d3608dc357403f9402238c16689f6807b00fc01e803911e1117622e892901e624ba0b9c17502e605da246c4cb0156123228bc543092a024a275c03911a5137607b80f914ed136e054888688bb03dc0788976886b117421a44cf813e133c020806a862b0114035428185022b4c1428ac085030a341408aca83df129418a41918322065c0f744d191b2028443e44cf899e02a40528854899f220c05088e2899713ac26788f4897b06440cb81f4896f083c0fa448d8146238a243c2bb04d1120e05180a710a9061e0818bb3168905de0c38483030a05dc5104483830e) (ReplayFast.packedGroup 6 0xd3c093805d00f210fc1d9823d06020d3c099856b0ae215cc25884bb09020484091824f04a200ac07b80a704021ec41c083bb026904ce5b586a50e8501e640a882d07022dac4fa81991401017609380ab06020e141a7823d076601e421f8425175601743bf85590ac6093c1288adb097212d4101820116d6048409181330056029c1dd407980f2202c49c855915b62dac4024079847a0c0419085590ac6159456d84b509022dac0908123049e09440158079030603dc2f0851d088106661558c2b0ad504ce09185170265049e28f83b081570d3c1d8819901560d4c09386a283e3092460c41278826115c09381f10d861adc3678b1f06f60b8c194856d109e2aec0ef825b0d2e2e0c37041f1884a2eac3bf855915b62c7c34441278dce1b34399844c815707c41d88385069e02ac20b83f1097d02ae05588251062210c3998b6a81570ecc11e837f088e28244fa8a0108ee00bc2b5857308fa12c42408251049e060c05580fb06720bd45cf8127055620520f8c3b109820b3c1be84c100ea07c2167caf7106907c6594850c83330ec41678353069e104c3c38199094219fc36d81f10d191286250837b0d761b0c30286888943084c34186b709a21b3a0ccc6d90d820dec0cc42cf87620d3c0d4c1bb047a12840d4837f07020b3c38484b3100106ee26f84e103760b3a268c07b065222f20ccc6e703321b3416788bd1172158c17a8c28897f28242fa844b142512ce03d8b6e8943277c29889ea8377158c25a8af7037511ae37486d106521b7219cc5e90671114e124857488a3307c504444d8db22c7c36042df87d60b7a20dc41b13bd10de116897888632c7c35141a9870206a2216cbab0d69108632a865b0cb2194c21b8644883704c446e441787020dfc3d44413887e111c36c43e18c2a00cc30443af87020dfc32a40818102199a1a9c0810da10496092876086770e141a941d186f20742161c3690585001618285388007001400142a9823e0aa2197c37106ea1772177c2f501a5035600b805501a90b7e11e8762857b2ecc2ca42a58a9e0cba114c81108d5084621f84be83b7200c34941cf8d5610fc35741c98392220409585e7084107262ec88e6837b0a4c0c5c2bd031506ae1ec84028333104c35a4141838206f446b4037841200da089c9c30862277a01bc1130282066401b811704522fca01bc1c90332044c0a08037060204a40f48137027202cc5eb831d0c96045c0a885f70452076c53e8959132623fc4518a7302060b2c03680a50da506660cc814102260d9c0d54199806e050408981c917ae04dc18e81cf03d2106400f81990c9617dc17784310a91073e09d81c902260504325836701b20ebc10884b28393050400f8a150862274a0ccc42d038a299a089c117022604dc20b414595260b2c482411389a20504530811308a205140e480b9006e0a9419d81390c9a066422681410822101402381cf1012087a152c199089a07242288113028a00dc0a0831d0756011c16f82dd039e2edc2fb82a4833300dc0898451073a0c740cc827f052200dc089844d02820e14180812903b6296c4c5894b14ae02fc17a81e0833300dc0898451073a04ec18e8047039205041f08199022e106a226c1e908a1105e115844c8227134422881c917f200dc08984510282298409d8417150d1146268844c85cf29ec4ac811f1145072626881c8843f2a7c457811f12c9072622881410391076e54d8965151a0bd40e241138276044c0ed821f083a0b9a228c44d09ca050427441c982760722226c14113c103ce07984d8888b17ec5208a1f038623da20dca8708a6106a0a0c3f9028111062b389fc882f06b46044389929a047c44b42b7871227220a0c141029a00da152c219054a071210cc94b112a047c52e4141806e105c1a7812902820d9c232820901b2007c10c8441020209ac09c813702a223bc18e827b004a05bc15b4441841220ac4e1843198120dd4208421982820d9c00f8465082e08545e683e9109608620a0c03701b2045c115847b0b2608241d189c3038a166c4ed8141063a2c544eb82f51261105e01b8c01006e185c23d421993b608644ef441584f60c72173c31d008e0b9a18fc415082e0c7a0e2c1c50ebd0c4e21f84450fb10c461898310858f0b1c22044118d621eba163c2c70596245201fc5ff007d0eee05f84d887670dcc4fe828913e10dce145828713e50c361d983ba856f0c34414838b06e60ada1ddc9cb01ee24d21c9c185186d0c3652c8995146a0c34480437394b6265c48185bf144d06b611b81ac861b16fc51242d58516012a10cc38b13b1072e19f8a0c83932a1c530824b147906364dc88df13622c240c641c583fa1ee20d3c9ff08ca27620aec1c5138505463c78be2824b07f43e14037824a1dac09287c7013200dc092835b1722157c285859d0f7900de09280370fc504960928099034e045c01b809904560542092c117024905461c28790824b00dc04c8125069e05440ae80cd03920dd43d441c9845618020aec81b0fe220cc1ba81d5046e10c410c868e82a30dc40ae8151163e15ac23e8b910f7505463f68373103d049601b822b01320364092815113ba258409d80cd150a08ec3a3415186b60d5441941258456111c1b8815d153a0d6c33a874a806f026408b8036818f014c0a84037806e1dac01b87c7006e0e141a980c70fee)))) (q (q (q (ReplayFast.packedGroup 6 0x12ac2fb84f7054e1afa006c259158a0034588839d0b610036562894901e2004452380e9070a03f40068823112617441548a4f073a29440738a4a801b004452380fd01d20a1c1c288f70baa0b6428184ff09de125412e800d012204b452840fd82be23dc1658a5081df047c5d3892681d30a9c155812080230e1405d83a5074229445258a4f01ea0c1408c8a4305e20a24077894901fa078400880e9054e0abc090c3e91125046652883a514960e84527838502320954562894901de0a3c14b8a5282370aec1f4411994a20e9452583a1149e0e14522828301de0446562894881fb04a45e840ef860a0bcc05f80ef06ae04b408f88f71046224a077c2f307c5019e033818b149e29441c387b481cf0c1433840e5833614da071c23d033d02f61798332815704ac38084f881370a8c035819b0329020e15e81028103010c5a54079804e0eb203ac23904e101a623789ee80cb10fc5d28bbf0aad017e5f381ad0e6900fe032860700ca0d3c1b28069007e017c2b184b50cfa2b6434e4069848a132c4f74065804e2e3c04d403d95622a9417a896c805b083c2d5402786ce00f40168027073e1f8c08b8b41048627ba01ec02d0d5a009c1cf803d13c208f45ba89ee807b1f8c016c34f005a00f412d8638807b00b401382dd069e00f41898117015500f6013802d006e0b74168834f0f7a1e943d983eb1642158427d82b305620f9c37e8259186900b601382dd005a0d3c1278638805b009c16e839f00ea00b41a78245007a02c42cf805f1636048201ec2450162167c355402d804e01d41cf802d0412274c50a81db07021042016c02700d201d40f8808b05ca168421e81d9073e02c4016803d01fa020201ec425069e174c03c402d81620b942d081d906020e14016808301fa157418c8b5503e601940778b7507f6055c1f98483007a1a444f689b90726279a041c5d30d5502065aa80e303e501d6013839f00ea09143578795046a27ba03ac02705ba0e7c03a8c090412274a03ac05d069e07c404084610ac213340414069804e0b741cf8385069e02f404c80e501ce045c034811100ea19241bd864480eb01a4073842515be06642ac825915b601d2088cad7065211cc32040e78cd2193c33181110cb1039622a866d0cce19e4328844306520b8c1e584e310a219cc2af850b0a46077c207806f0c49038e10d80e6817b009c1cf80e3017a039450a40e787f613a2072c6a306f61a7a071c027073e1abc05ecb270162174a04dc08916ea2782044ca15130a04bc4f7408187da0fac383402786ca009a031c20b16c90176212842f1071009e013805d069e17dc031812701022f7421e86370c5618a431a812304b60e041f04081869e01740138063024e0964040866b0cee199432d83dd0b79020609a80750ada15ac285847d09c619242de864e80eb0fbc03a884d0c8101d658f80750cb2142c2af8baa80eb16f458f865880d3197c0d0863e80c701742fb802700c601a45ee843d022e18dc1a786a901122b8c5cf4069822e018c01380690cd619dc332861506520dfc5044069804e018c1a7813280c7009c0934061825e25da013c05d070a0ec42fb8061004e00dc04c8bdd063a282c21e80fd01c6137c08b87a316822c742b787df0fb60ed43dd87930f62054c22c87d50df603040b283d7096d009e01386ad00c301742fb8385069e018c030809917ba10f4055852d0761018e08b80618762009c0e783530d421814343405f864210b201fc9e1044208240ed89d2804f017409480270046099c136806300ce026c2ae8437053a091c1158250804f01741d880810bee04a408c80e500ea0fc41fc848d004e0e3c031806100be09bc13383b7020e00940f5816f061a05dc01e803f03660f1c32180e708a223ac60d828f089600b41ea403f97fe25e2013c3b100ba03941fc85f7025201d424683f1034a046c0408385037202f40db821d0442086c5738069007a05640b1802704ca01ac07781410a2205dc24685751376280c29a803f0acd0506228897511d60a3c0c28535031a05040e640e58f0e04641d880810bee04a41c2834f03522f7418e8249087a03945a980ef184a0fc40b981bb059e2bdc1c08bf1137614f429a82e8859f04a422941bb825209242ba831b037502062fb8129069e03f404080d9179e0c74033826f020e06a2128c41b13a902060118bcf00ce099a02ec34f00ba0ec404082510c6e020412dc635087e00cc08b862684a30d3c31b824f8112093c327860b0c8a0e04109424f89c6156456d824f087e1aa458e424f8c262dac32c40898cc610fc212808883330fbc0cc8033022e19020ccc4e30ab22b6c2af852307de2c7c32c842106520f2c57083cf0cae2e5c31141358c8e197c33183eb084a11842ac8adb163e194a099c133026a06642b5847d09c6182c1c08644833306643088b6b0ca906661bf8b1f0c1904d61f781350426193a09acb6709c504ce30786470cbe198c1bf82de8113183c323865301122c6c56f412781020ec2091c42508b62b7a02ec05d076200dc08b852d02461e8c5a0812717061f7c3dd87db02a61f52093cb410f461e1c11682431501048e1a783130157048c2ac8adb0155048e5d58b9f0642202a055c6a5035a2c8c397405d80ba1ab402e83b106a602ac3554121887e132c58e40ab869e029e212843f00f31dfc343405d8156) (ReplayFast.packedGroup 6 0x12a45e940178a0627840048a9b01ae259400b801905e62a7c0248a950742007a024c0091536001c548828300fe0b6a003c0091536035c4b2801700320bcc54f87530bee0a9c15f88af009202b42488923000d02b6063899d01ae259425485328093035c00480191536259417980488033031c4ce80d712ca02fc07880d1093a129429940178012031c41e400993c2031c004815f0a09002600480c7133a035c0f789648013031c4ce80d712ca02fc07880e901ca037c0748147073a2a7c1d2810d01ae259417b8a8d0536005c00c8037001206442014019821a037c074814701ae25941ce8a9f05ee2a3414d801702ea2a841d28a95070a031c4ce80f1005600ec0678139121202941658423080e22bc54883e9016602b4153816300a2006458b40e98c0e037c1ce810d01ae2c0c10f40e581a2039c06940df93c217bc07280c7133a035c4b280df05360a5454880e902060c2455040e9951a2a54063899d095613d40848aa081cb0a7c06fc349021a278206bcac513c103561c58aa0818f00444f040b98ea60a6415c82e08093031c54f404194c205fc0208a18808725941c283a1153e087c1df404194c205e40c18a2b02aa28f200cc19b15460a341428a9515220e940874001952a22bc054810b0172000455180e5008601045488a8d15360aac0248aa0800313c454a88af015200640cb80011432035454d83c30f022672000c8af152a00640cb80d701be000206bc0d71521037e0f3820681af126c54a88af021601fc607812902721794484407f8592001e0af8908800313c424980a912ca09fc14a829115362a343a980f90556000413184e700fe0edc00381a5062e2c3c0bd8a2a81ab09fc14a829b15222a3412982ab0771033614182891522095454640c7804e007a055ca65025a23e204dc4970c39024611b8bbc810f168412240818f960dd432c4079846e19ba035c3a1004d019e31a81fd0c4100fe1ce803e80b3007c03387be80af10fc5d28bbf02d901561cf83a30736011a029c33f07190026004809a808f002403c403f801200fa013c009004d011600482a0808700243594041801215da016c0090369006e00484a2803300242974017801201aa00ac3610d41004e1ad8a108013002402a80530292004c1c280090af2011c020804301320c7432683a7080a16ea009c0c7001300242bc8013069e0d6c1b083630f6a175c02283cc802715e402980470086006c01680150026300418e80d5110a16ec10b85988027005401683850032172400485790132004a00ac02d070a17242bc801501321c9a00ac5c30b920064016804705ca010c191843d1802002400a81170b0900562128017002a04740a182310f5616e2016c0190b9200240238043010210ec0168a0908e627ec4c083070b9e045c2c6402d865e007a00dc0190b920024022801b005a0dd400f4045841a015402c8365029a0b74276402d8032172400480470082006c016807d029a007c21d83f70eb900b610a8598803715e42c385db0b4a045c23885ca803317240208043183a006c00c83790702177a00dc0470082010c00c870b063a0e6c2e94019802e0054094811d0082010c4ef821b17f9004e10985908013171400b8013002a04740048367018e0d9c040843b0af2007c00d805906d2099c06a801500a6021c1a78055008e010402180570122239417084cf0dbe20ac0d38373126a25f40f689f8801315e401b806f00aa011c021805906d600241a4831c801315e401b806f06d6031c233812900aa0114020804300ae01641a3801f071a1004048820f0011004e08b80130446015402b80d50059004e02a805300ae01641248019041a004c1b482250ab500661248055002e035c0298149003216142bc8041008607242328250803315e41248055002e035c02981490032006c020804300ae016420c8167015603340e4836706d2099c17082fb03550336020804500aa005c2bc80d70b0615f42c4857f019a071c1ef40c58516159a055c05300ae074a040c05500b20d240404091812217ac19585e281231c0c19385f280fb0b1c23140678e061f72018c23d0f2900364e0809113822944088813911ee01f452382cb0baa019c525810d018a26240778129001a03c405f8407148a011c14a8031119a224c2f284990952037c180834080fb04ec520813911ee019c525810d01de02ec14f831500d6287c0e185a280cf03144c48129001a0c1409c813b11ee03a4082810b1292040c22784a7148e123c03e889300ce085408d85b080fb2524520898901de003403680a10156287c3c782a700fa055c01b40e9958a04ec520813911ee03144c48305064a03bc0068949017e113c52380bb01d201ac18a8081143e070c2d340ef9382003408040e9929209fc14f82990526292c5218b11148a03e412982cd060609d4279849f01a20bbc073c1dd006d031609b8091829600364e0800d131200460628137170900364e08011148e00340af88f70baa024452780e7129203c405f80ef11260fa4528840704ae2912073c0910022030c1d5400d82be2b144a48a510022291c47b85d5080e29140068a43158a25240488a4f05e6292c12a80e7060216d2073cac51292294447b812d0022291c16583850706040a048cac5129200345218011148e0e745288a4b060a0a2c0af88f70baa04b40f68103148a)) (q (ReplayFast.packedGroup 6 0xe608b878c805700dc1a7835b06b21f543cf848900561bda01ac12902961f243eb8379047a09244f5402b8fae185c3e08447006a1cb2014c7d300521f541b384790f5a0e040228b810ec900a601580290f3e18cc1b1806280570e043d64029825202dc600818117921f043d68b5b0e5a090404687d104e609244854021822e2952006c47b0001001e1168000800b020c0738186800700140018037029202ec60b891f0296303c2018aed07b1001606d8003006e052460b891f0036001c60780bb015e00dc006800505ce25640008a7311fe228c26384dd045e139453e8a77034a299c165828b0382026c28b82ab045206140be8a6f14fe05ac50b4005800a000427285c0800b02bc002800d00021394010824b1221008600680bb006e00841258aac804300340c180af0042052c1c282cb049625bc07b802904c20a2c2638ab2805300a404f8566800b003400084e5049622da001c0db012601fc01b8149017602bc60b891f0036001c00180051136217c05c8b75018e22c2002c037023e2574465895116ea031c4b34003812601fc01b814b07460e9c0a480af013e305c48f801b000e303c04e82cb0006047c156800512a6086435f8b7509fe0e2424a81310bc900161c2800512be25145ba824b12d1001601482cb007203ec14586bf00a214040c1817902fe123c49f893d0c3a06940c44003812600dc6078007182e247c00d8149013e02bc03f809d02960e9c002886710da03ec4328183059600e41c2803700060c040158041026221ac5ba87ee8083163c0fe858080570a2c028835f05a9000e14582cb007203ac430812d060a000c2c583c8800b00dc6078007182e247c00d8149015e01fc049809d02960e8c1d38385000a0864444889d16ea0a2c1c481c10262025424c851b00820c0418280eb10e1001603f8037181e305c48f801b02960e9c00282f30145001603f8037181e001c60b891f003605240578093013a00140c1888b16ea22340988048800b00dc0a583a300b603dc03f802b0126303c0038c17123e006c0a4809f015e027401c83a7070a02ac07580ad0516012c002830304f221da056c14b074e02f443c40ab80720e1418082d5014722a44478b75049622ca04ec037013a216442b885b16ea092c42e409d806e047c46388c511862dd412588c8812700dc0a583a3182e247c00d8007181e036c2e68553006e02945ba80aa80ff00dc0a583a30292305c48f801b000e303c03f8a7903d200dc0a58c0b07460e9c56a828b01f622fc5268183015e24842a18495153a2dd433081c10b6604ac00889aa80ff00dc0a583a3074e052405d80af013e001c607809d03d2024c008807e812700dc6078007182e052c48f801b0292027c05780bb074e0e8c04e81e9018a004418080cd0146076c4aa8a71113e28bc08184ab093623ec16581c10125028e4c7898710f6234c4d389a90146060c0e080ac818b00dc075807f018a0336098812f11a50316062895514e223ec44f8a75131e0b2c2f280bf060a2bbc26440c5806e076a03fc07f12d6267c5578a63121a2aa43f28a3f005602fc09683050516060c1e4409d806e052460b891f0036001c607803702960e8c1d380bb015e07a45ba81450432027c1c280a30fde02745498905152e060c01c80c4818f04c40ed40bd825a076a05cc8a7023e2572056c28b0596145a04ec09d147102ae1258660814b2a744b1811f1159028e07d80f712e1001e01b800681432ad4096890c813b222c08f8940811f2d34027804d075d022e0868344810b02ac4c6407f807613aa035c3bd0cf5013e2e38606809b0d8c04e40498d2a07f4366404580de119a021c1390295010607c80bc804f109c21c4019873201aa00bc37b037d005600a86ac801322d442e812d10e9001e0f581488003278400080071212028c51e80a1115e029454a804d013e002454d80c7133a035c4b280bf01e22a8441e8505099212bc2838017153e022c1d081af010a02e458b8082802f0e1c05e4007904604e400088af009a02a454a80091536035c063899d12ca02fc41e8043029500060048a9b0002001c06a8a94800f005c4848001070a002454d80c7133a035c4b280bf01e200645488aa1107a14141c384c913c22a7c25384ab095e02ec05c81bd093e141c0c38083115e001c19a81dd031e07fc01b814f14c1006600b890900122a6c063899d01ae259414181ed1541005e0af89e0800f002454d80c7133a035c4b280bf01e20cb400b80d080030024063883d000e002454d80c7133a035c4b280bf01e2005c00c804502ea00041998519093e034c0ee89e513c100060228019000e005c056850300122a6c063899d01ae259405f875305e62a7c02084c9011e12ac381802707422a8454a8049121204e4000404980122a6c06b8965018e26740f686bf165a2a42000c42b17922a8c0008185001901064f080c700822672022c019000e005c0048a9b018e267406b8965017e03c4015803b0096147424282f30e06129454f84c9004e01065508505025e02bc1628a868033001c00b80c7133a035c4b280bf0056298402080f2802f002454d80c7133a035c4b280bf01e2013c1458289051e033454a8a8d154627840228a6101c212b425384d5093e005c58b85950662081200bc269090e0ae410f400780122a6c063899d01ae25940038a91002e) (ReplayFast.packedGroup 6 0x1bf4375823b00161bf400786f50df6002437986f1088e067c30c401984360002007c00b0df6003c00586fd003a008437686fb0032156456d81f680431bf41ba86ee803b1bf400e8379022e19f200ec00b0dfa1bec37885270df1006622f8bab0df1003e1ad8618800f001c005c01d001608dc219801902520bac010802903ba003c012843f08521c0c016862f06e20b8c5d2805700ca15b42b882030402142c289852308fe0d0c57f830f08160a1407682fd06a200bc129817103ae037425384ab098a13d429f825f004e0e5416b8276805b0084005800f05d60094381843306aa1d5400e823716f61ea2012c00f001600a4010801d046e10cc0128489069e0da43d08b7b00a22092012c00f0016008400e8237086600941a783690f422dec41280790e29009631a800b001e008400e8237086600641aa8b7b104a0dd455a813b141d003e0058029003a08dc219802506ea11d42b5857115d211fc007866300c61e641b484890a4a1c42007c01d001608dc219802506ea11d42b8847f0ad62ba417580290042003c02c832b00c61e6c1b484890a4a1c3a007c029005a003c24480430c35003e012843300160d3c1b4800f0f31010e00e800b046e10cc012837508ea30bc2b5402d803a002c11b8433004a0dd423a857108fe0bac0148021067e018c3aa83950f320d3c1688489058601c4160891c804b0bac005802900420cfc00e823708660a94329881d10360dc45d2857108fe0e443ce83950f320d3c168848900860e32010c01d001608dc219801905d6185c01680370c4200943d0866301020d44010402d803a002c01687af087e2e54392402d801610cc00e8617005a2f541a7804b00a30dd413e404b8f321e843958796805b185c00e843300160bac0148227005a1e643d086290f2e1c0c1aa8754805b08dc01686ef0c561a04206402d86ea01e416986f106a20242014c019003a002c17580370c4200940ea8081047e187a00ec04b0c4e10cc00c803700de014c1b48569091200b400e805107ee00a2029c04b0f0a012c029857108fe10cc005878300c70d643c54053801610cc3c2837503461c8a005c433001618e2014c2eb0051010e05982c280530da430b80528017002c01486170dfe1e943d9815b15f100a600581a5003200dc03782eb067e0cec021897313b62edc54c88a900f600a440340438f660bac19d833f00c61bfc021846503960bac19f833b00c6002c0d28bb702a21e9403d82d31175010e175805b140e09ac0a8804304f201f2031c2eb003200dc19d833f001606941b48515022a01445048a0706de0d5441a40518bfa1cc2005c019006e0bac00583690c2e122419f833b0e261c3438b835506de2b52005c7a50dfe006401b804b0dfa1ecc3de87e105a611a4113806f05d61c0c1cb852b0a5213ec204800b018206741ff83fd03f6090c3fd404b822e0062010c6590c9e0b4c5de86788033008400c82eb0296007c12489eb03a20ddc410865d06aa01a2020c3370b510086175801f0c0e008402086c50dd2012c34c806f12e611b435c834f05a61b4438183970a5613ec34284090dc60a74083802280830bac0a5802113be0bac00f802b86ea1a7a010c2eb02960064010802b00820da410d814d027a27aa020c2eb003e0084303804106b21a72020c2eb0296006410d8068805700841118699004a1ba2010c6af05d6052c00f80190d3e0dd412289ea8033006401082eb0296007c1048112804300640108030803300c4175801f0462088c112814b041200ac232801909d100ae11180d9069a0b94175814b019200ac00f86070d5e04f450783550d4100ae175814b046208f43e786390f7a0d540154031899608d40184025804a045c0284025886607740288037008200943e286bd0c4d0096020843303ba014401b8617004a18fc31d87a70c7900960ee8037004901060ee804100a30bac00f804b83fa0774175814b0412274c4e7815d07ee0ada024c449185a29b2022c0090f35010601b8638807b0e140048098804b078c316401987f630941e083490dbd00260048019029900260048055029900260048025022e00ee121805f13dd0096004813b17ea2fb460083e9022e04a41c2830100be2ae45568911116e02a4165806d0a41002600480110a8a011a004c24900121abc004814d069e0d9c35680a70d550026004823d1809002601d8c01029a0e8c1ce8c17123e0c7c18e841f171617dc1f48ac502be10540048025004605bc042803d03ea064c1108169078a0fd40228041088a1c92022c6390dfa01ec3d240418702170201ecc09082207141c0803c8077011c19e803b17be07e40cd84030736053201dc047180205341cd804113de13a418084cb018602d422e89e113a6281410e81db09b612f4037893b130a14d41fa8157062200ec05f8281086a0f22020c047029a0e6c0208a15025e2612020c39b13dd00ae60e8bc900562204097897e807300dc033403583b2064a015c0d9110900a61b7879a80171f5c00586a7005200d2005c63300721f5401b806f15ca1f243eb80390faa1f4c319802b00161f0430b879f03ca1eb201cc7d700161f0402087c918021e7c319836300710106319835b00731f4c108872c80171f5c3db86330fa601041958443070a002c5bd8bb5046e00e435340418f9201043538301013218ca020c0290fad))) (q (q (ReplayFast.packedGroup 5 0x2c01c8209001e000c08280ff1322008c47e801714bd008e0a58bc90b9a015453e40178256012c5324015822e2cc400586390c6a00e42fa400f9662082401c89ce800301ac00a814b002a00040af8069001e07a40358023004a305c00180ff004e0fa400b8072804f0294005827b004e00a4096892b023e21ca014c8c7023e216a013ca9711562a3c4b0890507a62662000c015004a01ac2458000804301b40668921025626aa00fc14d0bd9005610480250072270a009c0410262233a007c10d00050036029804d004d002e00586930d56002c10488030056003c01786308017005434d800b0042181c006801f029600bc009400d801e1aaa005c0330016003402e80288057005434d4029805600a2019c0330017015400540338296017401f8a14802b1abc01586a3088e00cc00a8606806700cc0104039838a3024021843f0072076c02880e300cd010e01c8c09038a01440ed823d0822010c1c0847517521f2a021c76700a200240928b1f0ad611f41b68066808304bc02740058252001201fc04105fd00b655c8925025626b2013c02706be00b200bc0cb169d003e005800f00861b42007c0210c0e1a7c004800b007e0f6c1f683e5001e10fc022856b08fa24e42b984810ade13f403286c70d921a2c083823b0d2a005c1264045963e1a94346403f8d3e109458c855915b60d4c015843080171a84005869f0012011401086ab0d46138c2af85230a160d74212845508860ca417184c3081e01bc01f81df0d3100fe429803f10a1002e005869f00121aac0108425008a1b54364835d09861b8a005c04500120084355800b07960ad41e886d680171a7c004804500421aac3638425054e002c26186d0808b008435580450d3a0b7460080970d3e00040d886dd08860b7420183cf0dca150426b855108d608ca022c0630d3e01c42ac8adb008901c6031800b1755018e34f82dd1802025c03b8bc900c500ae004814b003e00bc0158a1480db02844cf406580ca084c1b086ca80cb104c351837b00ca15ac23e89390d750196352868680bb0154017402980521f843de863900ba0d8403682450062019455b89ef073a002417c87c680db00a411086af001e01d439a406b806e01a200ec01d000101a631c86270c3e058431a4065829627ba031cb5b0809014e0298666808b2c7c022405980b226a442089aa80b3016456a8309158501664208b88809f04b446f400b8016013a02bc00b011d0036005800c80a7002c035405180161da2025c00b09c9010e0058af6805f002c23d402d801620ea014c00b0fc5009e0058818804b002c115401580160052010c00b0d590076005822e801f) (ReplayFast.packedGroup 4 0x40ee814b02020c2c094813b00be055c55c896f1566299c4d18a2d060a02fc00281790e0617c200ac003005e00ea005c00b00060054018802f13dd0056122800b8016004e001802e80170064005859f027e0222007c01b001b2bcc0d540098296000e0018055001a003c00e800b00060d2c562815f00aa00242f68023010e10745ba8192801b004c0004003803a003c48f8c1702be000c1d485550016008c00c82448007003c0068b4f016e303417680b300060472006c00f182e016c13380170012007c13c802502be0e9c00682450029005e0078ac507d2305c02d82670042009c1d38b070072005a013c00f182e0eac0a6808a8043003c60b80090042009604583aa8043016c0078c17001209e42f68267158a057c1d3800d002a086c01a40158016008402b823d002a2ac2011c02d0bf2244409689a2801f002400e800f016215ec023400f80460074005800f004625e40948b7480472c9c00ec03d0039003600680590a75007608b8068802f253c0248798801f003c5fe401593422aac5528aa701ea094c1838bda8027000c00e400f802601044bd4003822e1f3459882090072000c0058015002e2fec007401780062cc401c82090f9a04fc00ac00b002a00444e2813111b500560428131025e2342007c0611389000e5988015006e)) (q (ReplayFast.packedGroup 1 0x600a8001000a0434326800304d604040178b1317b200340034005800a000c00a8105000209ac080802f0a9a2c4c0078006800b004c00180150022) (ReplayFast.packedGroup 0 0x1022e002c00081170011)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15786 : (runProg 6 (evenMask 217) (s15786,get4 s15786 0) p15786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h119 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5654 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1412 32),(R (R Z7476 u16 16) u111 111),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u120 Z2905 120),(R Z4721 u124 124)⟩,⟨⟨Z264,(R Z6784 u16 16),Z264,Z264⟩,⟨(R u4 Z1825 4),(R Z7733 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3339,(R Z4918 u124 124)⟩,⟨⟨(R u68 Z580 68),(R Z6995 u30 30),(R u68 Z580 68),(R u68 Z580 68)⟩,Z2189,Z3690,(R Z5112 u124 124)⟩,⟨⟨(R u4 Z986 4),(R (R Z7199 u16 16) u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2421,Z4057,(R (R Z5416 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5716 u103 103) u106 106) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1531,Z7586,Z1531,Z1531⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z4784 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z335 4),(R Z6836 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3417,(R (R (R Z4956 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R (R Z675 u13 13) u16 16) u30 30),(R Z7031 u111 111),(R (R (R Z675 u13 13) u16 16) u30 30),(R (R (R Z675 u13 13) u16 16) u30 30)⟩,(R Z2240 u111 111),Z3754,(R Z5199 u87 87)⟩,⟨⟨(R u53 Z1038 53),(R Z7262 u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2495,(R (R (R Z4194 u27 27) u87 87) u91 91),(R (R (R Z5451 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5809 u115 115),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1573,(R Z7659 u64 64),Z1573,Z1573⟩,(R u57 Z3001 57),(R Z4817 u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z6886 u16 16),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z7822 u64 64),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3501,(R (R Z5009 u103 103) u124 124)⟩,⟨⟨(R u77 Z743 77),(R Z7108 u30 30),(R u77 Z743 77),(R u77 Z743 77)⟩,(R Z2290 u106 106),Z3823,(R (R Z5259 u87 87) u103 103)⟩,⟨⟨Z1137,(R (R Z7433 u16 16) u64 64),Z1137,Z1137⟩,Z2602,(R (R (R Z4358 u27 27) u91 91) u124 124),(R (R Z5475 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6731,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1736,(R (R Z7696 u30 30) u64 64),Z1736,Z1736⟩,(R Z3183 u30 30),(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R Z517 u27 27),(R Z6939 u16 16),(R Z517 u27 27),(R Z517 u27 27)⟩,(R Z2078 u103 103),Z3596,Z5045⟩,⟨⟨Z897,(R Z7133 u30 30),Z897,Z897⟩,Z2367,Z3877,(R (R Z5318 u27 27) u91 91)⟩,⟨⟨Z1302,(R (R (R Z7452 u16 16) u30 30) u64 64),Z1302,Z1302⟩,(R u53 Z2735 53),(R (R Z4543 u103 103) u124 124),(R (R (R (R Z5507 u27 27) u91 91) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5665 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z7480 u16 16) u111 111),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R u57 Z2920 57),(R Z4737 u78 78)⟩,⟨⟨(R Z279 u78 78),Z6818,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u4 Z1833 4),(R Z7743 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3355,(R (R Z4926 u87 87) u103 103)⟩,⟨⟨(R u68 Z587 68),(R (R Z7000 u30 30) u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2207,Z3707,(R Z5139 u103 103)⟩,⟨⟨(R u68 Z999 68),(R Z7237 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2456,(R Z4084 u106 106),(R (R Z5422 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5724 u103 103) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z7594 u30 30) u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u57 Z2949 57),(R (R (R Z4801 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z347 4),(R Z6843 u30 30),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1935,Z7783,Z1935,Z1935⟩,Z3425,(R (R (R Z4961 u27 27) u91 91) u115 115)⟩,⟨⟨Z705,(R Z7038 u16 16),Z705,Z705⟩,Z2245,Z3760,(R (R (R Z5213 u27 27) u87 87) u91 91)⟩,⟨⟨(R Z1098 u30 30),Z7283,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2500,(R (R Z4241 u87 87) u124 124),(R (R (R Z5455 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5851 u124 124) u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),Z7678,(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩,(R u57 Z3013 57),(R Z4840 u78 78)⟩,⟨⟨(R u65 Z428 65),Z6892,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1984,(R (R Z7831 u64 64) u111 111),Z1984,Z1984⟩,Z3527,(R Z5015 u106 106)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7117 u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R (R Z2294 u106 106) u124 124),Z3858,(R (R (R Z5274 u87 87) u106 106) u124 124)⟩,⟨⟨(R u32 Z1187 32),(R Z7438 u16 16),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R (R Z2611 u113 113) u118 118),(R (R (R Z4368 u27 27) u91 91) u127 127),(R (R Z5488 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6738 u30 30),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1761,Z7706,Z1761,Z1761⟩,(R (R Z3206 u118 118) u125 125),(R (R Z4873 u78 78) u124 124)⟩,⟨⟨(R Z543 u91 91),(R (R Z6943 u16 16) u111 111),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u121 Z2125 121),Z3619,(R (R Z5055 u124 124) u127 127)⟩,⟨⟨Z913,Z7140,Z913,Z913⟩,(R u109 Z2382 109),Z3881,(R (R Z5325 u27 27) u91 91)⟩,⟨⟨Z1329,(R Z7457 u16 16),Z1329,Z1329⟩,(R u53 Z2760 53),(R (R Z4579 u106 106) u124 124),Z5523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7485 u16 16) u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u57 Z2928 57),(R Z4742 u78 78)⟩,⟨⟨Z303,(R Z6826 u111 111),Z303,Z303⟩,⟨(R u68 Z1848 68),(R (R Z7753 u30 30) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3375,(R (R Z4934 u87 87) u124 124)⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R Z7008 u64 64),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,Z2217,Z3716,(R (R Z5154 u106 106) u124 124)⟩,⟨⟨(R u68 Z1008 68),(R Z7245 u111 111),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2477 u16 16) u64 64),(R Z4112 u124 124),(R (R (R Z5428 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5758 u106 106) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1553,Z7641,Z1553,Z1553⟩,(R u57 Z2953 57),(R (R (R Z4806 u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z367 68),Z6850,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1945,(R Z7788 u111 111),Z1945,Z1945⟩,Z3452,(R Z4992 u106 106)⟩,⟨⟨Z725,(R (R Z7072 u16 16) u30 30),Z725,Z725⟩,Z2256,Z3775,(R (R (R (R Z5219 u27 27) u87 87) u91 91) u124 124)⟩,⟨⟨Z1116,(R Z7414 u16 16),Z1116,Z1116⟩,(R Z2505 u111 111),(R Z4301 u124 124),(R (R (R Z5462 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6685 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z7686 u64 64) u111 111),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,(R Z3075 u64 64),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨Z462,Z6906,Z462,Z462⟩,⟨Z2030,(R (R Z7841 u64 64) u111 111),Z2030,Z2030⟩,Z3566,(R (R Z5020 u106 106) u127 127)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z7122,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2359,Z3862,(R Z5283 u87 87)⟩,⟨⟨(R u120 Z1224 120),(R Z7442 u16 16),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2668,(R Z4409 u124 124),(R (R (R Z5494 u27 27) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6753,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1765,Z7719,Z1765,Z1765⟩,(R (R Z3233 u55 55) u64 64),(R Z4887 u78 78)⟩,⟨⟨(R u4 Z548 4),Z6964,(R u4 Z548 4),(R u4 Z548 4)⟩,Z2147,Z3637,(R (R (R Z5092 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7163,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2407,Z3885,(R Z5353 u106 106)⟩,⟨⟨Z1336,(R Z7462 u16 16),Z1336,Z1336⟩,(R u120 (R u119 Z2890 119) 120),(R Z4611 u124 124),(R Z5542 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5707 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1473 u13 13),(R (R Z7530 u30 30) u64 64),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u121 Z2934 121),(R (R (R Z4753 u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z6831,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u68 Z1857 68),(R (R Z7760 u30 30) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3385,(R Z4951 u127 127)⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z7023,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,Z2235,Z3726,Z5176⟩,⟨⟨(R u68 Z1015 68),(R Z7253 u30 30),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2491,(R Z4170 u115 115),(R (R (R Z5444 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1561 32),(R Z7648 u30 30),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u121 Z2979 121),(R (R (R (R Z4812 u27 27) u78 78) u91 91) u127 127)⟩,⟨⟨(R u68 Z377 68),(R Z6860 u111 111),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1961,(R (R Z7795 u64 64) u111 111),Z1961,Z1961⟩,Z3460,(R Z5001 u127 127)⟩,⟨⟨(R u77 Z733 77),(R (R Z7079 u16 16) u111 111),(R u77 Z733 77),(R u77 Z733 77)⟩,Z2268,Z3789,(R (R Z5224 u87 87) u103 103)⟩,⟨⟨(R (R Z1126 u85 85) u118 118),(R Z7425 u16 16),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,Z2576,(R (R Z4324 u27 27) u91 91),(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6720,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1712,(R Z7691 u30 30),Z1712,Z1712⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z6934 u16 16),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z2052,Z3591,(R Z5026 u124 124)⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R Z7127 u64 64),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,Z2363,Z3873,(R (R Z5310 u87 87) u124 124)⟩,⟨⟨(R u121 Z1268 121),(R (R Z7447 u16 16) u30 30),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2716 u115 115) u124 124),(R Z4501 u124 124),(R (R (R (R Z5500 u27 27) u91 91) u115 115) u124 124)⟩⟩,⟨⟨⟨Z243,Z6759,Z243,Z243⟩,⟨(R Z1813 u103 103),(R Z7727 u111 111),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z3304 120),(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨(R u4 Z561 4),Z6983,(R u4 Z561 4),(R u4 Z561 4)⟩,Z2157,Z3674,(R (R (R Z5099 u27 27) u91 91) u124 124)⟩,⟨⟨(R u4 Z978 4),(R (R Z7192 u16 16) u30 30),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2411,(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z5380 u106 106)⟩,⟨⟨Z1340,(R Z7469 u16 16),Z1340,Z1340⟩,(R u120 (R u119 Z2894 119) 120),(R Z4681 u124 124),(R Z5556 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5658 u103 103) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1413 32),(R Z7477 u16 16),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u120 (R Z2911 u118 118) 120),(R Z4722 u124 124)⟩,⟨⟨Z270,(R Z6787 u16 16),Z270,Z270⟩,⟨(R u4 Z1827 4),(R Z7735 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3341,Z4919⟩,⟨⟨(R u68 Z581 68),(R Z6996 u30 30),(R u68 Z581 68),(R u68 Z581 68)⟩,Z2194,Z3691,Z5131⟩,⟨⟨(R u4 Z987 4),(R Z7200 u16 16),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2423 u45 45),Z4060,(R (R Z5419 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5718 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1533,(R Z7587 u64 64),Z1533,Z1533⟩,Z2946,(R (R Z4788 u78 78) u103 103)⟩,⟨⟨(R u4 Z340 4),(R Z6838 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u68 Z1864 68),(R (R Z7768 u30 30) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3420,(R (R Z4957 u27 27) u91 91)⟩,⟨⟨(R (R (R Z676 u13 13) u16 16) u30 30),(R Z7033 u64 64),(R (R (R Z676 u13 13) u16 16) u30 30),(R (R (R Z676 u13 13) u16 16) u30 30)⟩,(R Z2241 u111 111),Z3756,(R (R (R Z5208 u27 27) u87 87) u91 91)⟩,⟨⟨Z1044,(R Z7264 u64 64),Z1044,Z1044⟩,Z2496,(R (R (R Z4196 u27 27) u87 87) u91 91),(R (R Z5452 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5814 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R Z7666 u64 64),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127)⟩,(R u57 Z3002 57),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z6889,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1974 u101 101) u118 118),Z7823,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3503,(R Z5010 u103 103)⟩,⟨⟨(R Z756 u111 111),Z7109,(R Z756 u111 111),(R Z756 u111 111)⟩,(R (R Z2291 u106 106) u124 124),Z3830,(R (R Z5266 u87 87) u103 103)⟩,⟨⟨Z1146,(R (R Z7434 u16 16) u30 30),Z1146,Z1146⟩,Z2606,(R (R (R Z4360 u27 27) u91 91) u124 124),(R (R (R Z5478 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6733 u16 16),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1738,Z7701,Z1738,Z1738⟩,(R (R Z3184 u30 30) u64 64),(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨Z526,(R Z6940 u16 16),Z526,Z526⟩,(R u57 Z2086 57),Z3613,(R Z5046 u127 127)⟩,⟨⟨Z903,(R (R Z7134 u30 30) u111 111),Z903,Z903⟩,Z2368,Z3878,(R (R Z5320 u27 27) u91 91)⟩,⟨⟨(R Z1311 u30 30),(R Z7454 u16 16),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R (R u53 Z2736 53) u55 55),(R Z4556 u106 106),(R (R (R Z5508 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5669 u106 106) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z7481 u16 16),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u57 Z2921 57),(R Z4739 u78 78)⟩,⟨⟨(R Z280 u78 78),(R Z6819 u30 30),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u4 Z1836 4),(R Z7744 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3357,(R (R Z4927 u87 87) u106 106)⟩,⟨⟨(R u68 Z589 68),Z7002,(R u68 Z589 68),(R u68 Z589 68)⟩,Z2210,Z3710,(R (R Z5145 u103 103) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z7238 u30 30),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2459,Z4085,(R (R Z5424 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5737 u103 103) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7596 u30 30) u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u57 Z2950 57),(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103)⟩,⟨⟨(R u4 Z353 4),(R Z6844 u30 30),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1937,(R Z7784 u111 111),Z1937,Z1937⟩,Z3427,(R (R (R Z4963 u27 27) u91 91) u124 124)⟩,⟨⟨Z722,(R Z7043 u30 30),Z722,Z722⟩,Z2248,Z3761,(R (R (R Z5215 u27 27) u87 87) u91 91)⟩,⟨⟨(R Z1100 u30 30),(R Z7287 u111 111),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2501 u111 111),Z4258,(R (R (R Z5457 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5852 u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 Z1611 32),(R Z7681 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z3072,(R Z4842 u78 78)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z6895,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1986,(R Z7832 u64 64),Z1986,Z1986⟩,Z3530,(R (R Z5016 u106 106) u115 115)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z7118 u30 30),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R u109 (R u77 Z2328 77) 109),Z3859,(R (R Z5275 u87 87) u106 106)⟩,⟨⟨(R u32 Z1190 32),(R Z7439 u16 16),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R Z2634 u55 55),(R Z4380 u103 103),(R (R (R Z5491 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6739,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1762 u106 106),Z7707,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z3208 u118 118) u125 125),(R Z4874 u78 78)⟩,⟨⟨(R Z544 u91 91),(R Z6944 u16 16),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u121 (R u109 Z2126 109) 121),Z3620,(R (R (R Z5058 u27 27) u87 87) u91 91)⟩,⟨⟨Z914,Z7141,Z914,Z914⟩,Z2388,Z3882,(R (R (R Z5326 u27 27) u91 91) u127 127)⟩,⟨⟨Z1330,(R (R Z7458 u16 16) u111 111),Z1330,Z1330⟩,(R u53 Z2761 53),(R (R Z4580 u106 106) u124 124),(R Z5529 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5700 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1469 u30 30),(R (R Z7486 u16 16) u111 111),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2929 57),(R (R Z4748 u78 78) u124 124)⟩,⟨⟨Z304,(R Z6828 u64 64),Z304,Z304⟩,⟨(R u68 Z1851 68),(R Z7755 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3376,(R (R Z4937 u27 27) u91 91)⟩,⟨⟨(R u77 Z639 77),(R Z7015 u64 64),(R u77 Z639 77),(R u77 Z639 77)⟩,Z2223,Z3719,(R (R Z5156 u106 106) u127 127)⟩,⟨⟨(R u68 Z1010 68),(R Z7247 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2478 u16 16) u64 64),Z4126,(R (R Z5429 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5759 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1555 32),(R Z7642 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 Z2954 57),(R (R (R Z4807 u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z371 68),Z6851,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1948,(R Z7790 u64 64),Z1948,Z1948⟩,Z3455,Z4993⟩,⟨⟨(R (R Z726 u13 13) u16 16),(R Z7073 u16 16),(R (R Z726 u13 13) u16 16),(R (R Z726 u13 13) u16 16)⟩,Z2264,Z3778,(R (R (R Z5220 u27 27) u87 87) u91 91)⟩,⟨⟨Z1119,(R Z7418 u16 16),Z1119,Z1119⟩,(R u57 (R u53 Z2512 53) 57),(R Z4302 u124 124),(R (R (R (R Z5463 u27 27) u91 91) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6697 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u1 Z1663 1),(R Z7687 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z3078 u64 64),(R (R (R Z4849 u78 78) u103 103) u106 106)⟩,⟨⟨Z464,Z6913,Z464,Z464⟩,⟨Z2032,(R Z7842 u64 64),Z2032,Z2032⟩,Z3570,Z5022⟩,⟨⟨(R u1 Z817 1),Z7123,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2360,Z3863,(R (R Z5284 u87 87) u127 127)⟩,⟨⟨(R (R Z1229 u87 87) u96 96),(R (R Z7443 u16 16) u64 64),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2681,(R Z4410 u124 124),(R (R (R Z5496 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z6754 u30 30),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1782,(R Z7722 u64 64),Z1782,Z1782⟩,(R Z3234 u64 64),(R (R Z4893 u78 78) u127 127)⟩,⟨⟨(R u4 Z554 4),(R Z6970 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,Z2149,Z3644,(R (R Z5093 u27 27) u91 91)⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R Z7171 u64 64) u111 111),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,Z2408,Z3886,(R (R Z5363 u103 103) u106 106)⟩,⟨⟨Z1337,(R Z7463 u16 16),Z1337,Z1337⟩,(R u120 (R u119 Z2891 119) 120),(R Z4612 u124 124),(R (R Z5548 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5708 u103 103) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u77 Z1476 77),Z7567,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u121 Z2937 121),(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z6833,(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R u68 Z1859 68),(R (R Z7762 u30 30) u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3386,(R (R Z4952 u27 27) u91 91)⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z7026 u64 64),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,(R Z2236 u111 111),Z3727,(R (R Z5191 u124 124) u127 127)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7254 u30 30) u111 111),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2492,(R Z4177 u124 124),(R (R Z5445 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5788 u106 106) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1562 32),(R (R Z7649 u30 30) u111 111),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 Z2981 121),(R Z4814 u78 78)⟩,⟨⟨(R u68 Z378 68),Z6869,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1963,(R Z7809 u111 111),Z1963,Z1963⟩,Z3465,(R (R Z5002 u103 103) u106 106)⟩,⟨⟨(R u77 Z734 77),(R (R Z7081 u16 16) u64 64),(R u77 Z734 77),(R u77 Z734 77)⟩,Z2273,Z3799,(R (R Z5225 u87 87) u106 106)⟩,⟨⟨(R (R Z1127 u85 85) u118 118),(R Z7428 u16 16),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,Z2581,(R (R (R Z4328 u27 27) u91 91) u103 103),(R (R (R Z5471 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6721 u30 30),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1729,(R Z7692 u30 30),Z1729,Z1729⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z6935 u16 16),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R Z2055 u56 56),Z3593,Z5027⟩,⟨⟨Z864,(R Z7129 u30 30),Z864,Z864⟩,Z2364,Z3874,(R (R (R Z5311 u87 87) u124 124) u127 127)⟩,⟨⟨(R u121 Z1279 121),(R (R Z7448 u16 16) u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2724 53),(R (R Z4516 u103 103) u106 106),(R (R (R Z5501 u27 27) u91 91) u115 115)⟩⟩,⟨⟨⟨Z248,Z6760,Z248,Z248⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z7729 u64 64),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z4903 u78 78) u127 127)⟩,⟨⟨(R u4 Z566 4),Z6988,(R u4 Z566 4),(R u4 Z566 4)⟩,Z2159,Z3675,(R (R Z5100 u27 27) u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z7193 u16 16),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2418,(R (R Z4037 u78 78) u124 124),(R (R Z5381 u106 106) u127 127)⟩,⟨⟨Z1394,(R (R Z7471 u16 16) u111 111),Z1394,Z1394⟩,(R u120 (R u119 Z2895 119) 120),(R Z4682 u124 124),(R Z5569 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5660 u103 103) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1418 u27 27),(R (R Z7478 u16 16) u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u57 Z2914 57),(R (R Z4725 u124 124) u127 127)⟩,⟨⟨(R Z275 u78 78),(R (R Z6790 u16 16) u111 111),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u4 Z1828 4),(R Z7737 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3351,(R Z4920 u127 127)⟩,⟨⟨(R u68 Z583 68),(R Z6997 u30 30),(R u68 Z583 68),(R u68 Z583 68)⟩,Z2196,Z3692,(R Z5135 u124 124)⟩,⟨⟨(R u4 Z989 4),(R (R Z7201 u16 16) u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2454,(R (R Z4064 u27 27) u91 91),(R (R (R Z5420 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5722 u103 103) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1535,(R Z7591 u30 30),Z1535,Z1535⟩,(R u57 Z2947 57),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R u4 Z341 4),(R Z6839 u30 30),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u53 Z1874 53),(R Z7773 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3422,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R (R Z7035 u64 64) u111 111),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,Z2242,Z3757,(R (R (R (R Z5211 u27 27) u87 87) u91 91) u103 103)⟩,⟨⟨Z1076,Z7274,Z1076,Z1076⟩,Z2498,(R (R Z4212 u87 87) u103 103),(R (R (R Z5453 u27 27) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5815 u124 124) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z7672 u64 64),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u57 Z3010 57),(R (R Z4838 u78 78) u103 103)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z6890,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z7824 u111 111),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,Z3517,(R (R Z5011 u103 103) u127 127)⟩,⟨⟨Z791,Z7113,Z791,Z791⟩,(R (R Z2292 u106 106) u124 124),Z3837,(R (R (R Z5267 u87 87) u103 103) u127 127)⟩,⟨⟨Z1182,(R Z7435 u16 16),Z1182,Z1182⟩,(R (R Z2607 u113 113) u118 118),(R (R Z4364 u27 27) u91 91),(R (R Z5479 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6736,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1741,(R Z7702 u111 111),Z1741,Z1741⟩,Z3200,(R (R Z4866 u78 78) u106 106)⟩,⟨⟨(R Z540 u91 91),(R Z6941 u16 16),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u121 (R u109 Z2121 109) 121),Z3614,(R (R Z5050 u115 115) u127 127)⟩,⟨⟨Z908,(R (R Z7136 u30 30) u64 64),Z908,Z908⟩,(R u109 Z2376 109),Z3879,(R (R Z5321 u27 27) u91 91)⟩,⟨⟨(R Z1313 u30 30),(R Z7455 u16 16),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u53 Z2758 53),(R Z4567 u106 106),(R Z5521 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5671 u106 106) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z7482 u16 16) u64 64),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u57 Z2922 57),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨Z301,Z6820,Z301,Z301⟩,⟨(R u4 Z1837 4),(R (R Z7747 u30 30) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3359,(R Z4928 u87 87)⟩,⟨⟨(R u68 Z590 68),Z7005,(R u68 Z590 68),(R u68 Z590 68)⟩,Z2212,Z3713,(R (R Z5147 u103 103) u127 127)⟩,⟨⟨(R u68 Z1004 68),Z7239,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2465,Z4088,(R (R Z5425 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5750 u103 103) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7604 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u57 Z2951 57),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106)⟩,⟨⟨(R u68 Z361 68),(R (R Z6845 u30 30) u111 111),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1939,(R Z7786 u64 64),Z1939,Z1939⟩,Z3428,(R (R Z4964 u27 27) u91 91)⟩,⟨⟨Z723,Z7044,Z723,Z723⟩,Z2253,Z3762,(R (R (R Z5216 u27 27) u87 87) u91 91)⟩,⟨⟨(R Z1101 u30 30),(R (R Z7291 u64 64) u111 111),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2502 u111 111),(R Z4273 u106 106),(R (R (R Z5458 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5856 u115 115) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z7682 u111 111),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R Z3073 u64 64),(R Z4843 u78 78)⟩,⟨⟨Z459,(R Z6900 u64 64),Z459,Z459⟩,⟨Z1995,(R Z7834 u111 111),Z1995,Z1995⟩,Z3531,(R (R Z5018 u106 106) u124 124)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z7119,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),Z3860,(R (R (R Z5276 u87 87) u106 106) u127 127)⟩,⟨⟨(R Z1205 u56 56),(R Z7440 u16 16),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2639 u55 55),(R Z4384 u106 106),(R (R Z5492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6743,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1763 u106 106),Z7708,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R Z3209 u118 118) u125 125),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R Z545 u91 91),(R (R Z6945 u16 16) u64 64),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u121 (R u109 Z2128 109) 121),Z3633,(R (R Z5088 u27 27) u91 91)⟩,⟨⟨(R Z938 u27 27),(R Z7142 u111 111),(R Z938 u27 27),(R Z938 u27 27)⟩,(R (R Z2400 u78 78) u106 106),Z3883,(R Z5330 u106 106)⟩,⟨⟨Z1334,(R Z7459 u16 16),Z1334,Z1334⟩,(R u53 Z2762 53),(R Z4583 u106 106),(R (R Z5532 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5705 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R (R Z7487 u16 16) u64 64) u111 111),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,(R u121 Z2930 121),(R Z4749 u78 78)⟩,⟨⟨Z306,(R Z6829 u30 30),Z306,Z306⟩,⟨(R u68 Z1853 68),(R (R Z7758 u30 30) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3382,(R Z4942 u106 106)⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z7018,(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,Z2224,Z3721,(R Z5162 u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z7251 u30 30),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2479 u16 16) u64 64),(R (R Z4130 u27 27) u91 91),(R (R (R Z5430 u27 27) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5760 u106 106) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1556 32),(R Z7646 u30 30),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u57 Z2956 57),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124)⟩,⟨⟨(R u68 Z372 68),(R Z6853 u111 111),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1949,(R Z7791 u111 111),Z1949,Z1949⟩,Z3456,(R Z4999 u124 124)⟩,⟨⟨(R (R Z728 u13 13) u16 16),(R Z7077 u16 16),(R (R Z728 u13 13) u16 16),(R (R Z728 u13 13) u16 16)⟩,Z2266,Z3780,(R (R (R (R Z5221 u27 27) u87 87) u91 91) u127 127)⟩,⟨⟨(R (R Z1124 u85 85) u118 118),(R Z7421 u16 16),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,(R u57 (R u53 Z2518 53) 57),(R Z4303 u124 124),(R (R (R Z5466 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6716 u16 16),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u65 Z1689 65),(R Z7688 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4850 u78 78) u103 103)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z6916 u64 64),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z2035,(R Z7843 u111 111),Z2035,Z2035⟩,Z3586,Z5023⟩,⟨⟨(R u65 Z840 65),Z7124,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2361,Z3866,(R (R Z5295 u87 87) u124 124)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7444 u16 16) u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2692 u56 56),Z4414,(R (R Z5497 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z6755,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1787,Z7723,Z1787,Z1787⟩,(R (R Z3235 u55 55) u64 64),(R (R (R Z4897 u78 78) u115 115) u127 127)⟩,⟨⟨(R u4 Z555 4),Z6976,(R u4 Z555 4),(R u4 Z555 4)⟩,Z2151,Z3645,(R (R Z5095 u27 27) u91 91)⟩,⟨⟨Z970,(R Z7190 u16 16),Z970,Z970⟩,Z2409,(R Z3935 u106 106),(R Z5364 u103 103)⟩,⟨⟨Z1338,(R (R Z7465 u16 16) u111 111),Z1338,Z1338⟩,(R u120 (R u119 Z2892 119) 120),Z4651,(R Z5549 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u77 Z1479 77),Z7576,(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u121 Z2938 121),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z6834,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R u68 Z1860 68),(R (R Z7763 u30 30) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3412,(R (R Z4954 u27 27) u91 91)⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z7028 u111 111),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,(R Z2237 u111 111),Z3729,(R Z5194 u87 87)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7256 u30 30) u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2493,(R Z4178 u124 124),(R (R Z5447 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5801 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1563 32),(R (R Z7651 u30 30) u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2999,(R (R Z4815 u78 78) u103 103)⟩,⟨⟨Z384,(R Z6875 u111 111),Z384,Z384⟩,⟨Z1965,(R (R Z7816 u64 64) u111 111),Z1965,Z1965⟩,Z3488,(R Z5003 u103 103)⟩,⟨⟨Z737,Z7083,Z737,Z737⟩,Z2275,Z3801,(R Z5226 u87 87)⟩,⟨⟨Z1134,(R Z7429 u16 16),Z1134,Z1134⟩,Z2585,(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R (R (R Z5472 u27 27) u91 91) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6722,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1734,(R Z7693 u30 30),Z1734,Z1734⟩,(R (R Z3181 u30 30) u64 64),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R Z514 u27 27),(R (R Z6936 u16 16) u30 30),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u120 Z2070 120),Z3594,(R Z5028 u127 127)⟩,⟨⟨Z882,(R Z7131 u30 30),Z882,Z882⟩,Z2365,Z3875,(R (R (R Z5316 u27 27) u91 91) u103 103)⟩,⟨⟨Z1288,(R (R Z7449 u16 16) u30 30),Z1288,Z1288⟩,(R u53 Z2725 53),(R Z4520 u103 103),(R (R (R (R Z5502 u27 27) u91 91) u115 115) u127 127)⟩⟩,⟨⟨⟨Z250,(R Z6781 u16 16),Z250,Z250⟩,⟨(R Z1815 u115 115),(R (R Z7731 u64 64) u111 111),(R Z1815 u115 115),(R Z1815 u115 115)⟩,Z3331,(R (R Z4906 u27 27) u91 91)⟩,⟨⟨(R u68 Z574 68),(R Z6989 u111 111),(R u68 Z574 68),(R u68 Z574 68)⟩,Z2160,Z3684,(R (R (R Z5101 u27 27) u91 91) u127 127)⟩,⟨⟨(R u4 Z982 4),(R Z7197 u16 16),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2419,Z4052,(R Z5387 u124 124)⟩,⟨⟨(R u32 Z1407 32),(R Z7474 u16 16),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u120 Z2902 120),(R Z4683 u124 124),(R (R Z5585 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5662 u103 103) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7479 u16 16),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u57 Z2918 57),(R (R (R Z4736 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z276 u78 78),(R (R Z6792 u16 16) u64 64),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u4 Z1831 4),(R (R Z7740 u30 30) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3353,(R (R (R Z4922 u27 27) u87 87) u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R Z6998 u30 30) u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2198,Z3696,(R Z5137 u127 127)⟩,⟨⟨(R u4 Z990 4),Z7234,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2455,(R Z4080 u103 103),(R (R (R Z5421 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5723 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1544,(R Z7592 u30 30),Z1544,Z1544⟩,(R u57 Z2948 57),(R (R (R Z4799 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z346 4),(R Z6842 u30 30),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1924,(R Z7779 u111 111),Z1924,Z1924⟩,Z3424,(R (R Z4960 u27 27) u91 91)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z7036 u64 64),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,Z2243,Z3758,(R (R (R (R Z5212 u27 27) u87 87) u91 91) u106 106)⟩,⟨⟨Z1082,Z7279,Z1082,Z1082⟩,Z2499,(R Z4220 u87 87),(R (R (R (R Z5454 u27 27) u91 91) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5844 u115 115) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z7677 u64 64),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R u57 Z3011 57),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R u65 Z427 65),(R Z6891 u30 30),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1982,(R Z7827 u111 111),Z1982,Z1982⟩,Z3521,(R Z5012 u106 106)⟩,⟨⟨Z793,(R Z7115 u111 111),Z793,Z793⟩,(R Z2293 u124 124),Z3854,(R (R Z5268 u87 87) u106 106)⟩,⟨⟨(R u32 Z1184 32),(R Z7437 u16 16),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R Z2608 u113 113) u118 118),(R (R (R Z4366 u27 27) u91 91) u127 127),(R (R (R Z5480 u27 27) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6737,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1760 u106 106),(R Z7704 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z3205 u118 118) u125 125),(R (R (R Z4867 u78 78) u106 106) u127 127)⟩,⟨⟨Z541,(R Z6942 u16 16),Z541,Z541⟩,(R u121 Z2123 121),Z3615,(R Z5054 u124 124)⟩,⟨⟨Z911,Z7139,Z911,Z911⟩,(R u109 Z2377 109),Z3880,(R (R (R Z5324 u27 27) u91 91) u124 124)⟩,⟨⟨Z1328,(R Z7456 u16 16),Z1328,Z1328⟩,(R u53 Z2759 53),(R (R Z4577 u106 106) u124 124),(R Z5522 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5677 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z7483 u16 16) u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u57 Z2927 57),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z302,Z6824,Z302,Z302⟩,⟨(R u4 Z1838 4),(R Z7750 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3373,(R Z4930 u87 87)⟩,⟨⟨(R u68 Z592 68),(R Z7006 u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2213,Z3715,(R Z5148 u106 106)⟩,⟨⟨(R u68 Z1006 68),Z7244,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2475 u64 64),(R Z4109 u124 124),(R (R (R Z5426 u27 27) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z7639,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u57 Z2952 57),(R (R (R Z4804 u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z365 68),(R (R Z6847 u30 30) u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1942,Z7787,Z1942,Z1942⟩,Z3430,(R (R (R Z4965 u27 27) u91 91) u127 127)⟩,⟨⟨Z724,(R Z7071 u16 16),Z724,Z724⟩,Z2254,Z3763,(R (R (R (R Z5217 u27 27) u87 87) u91 91) u115 115)⟩,⟨⟨Z1114,(R Z7412 u16 16),Z1114,Z1114⟩,(R Z2504 u111 111),(R Z4275 u106 106),(R (R (R (R Z5461 u27 27) u91 91) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z6677 u111 111),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z7684 u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,(R Z3074 u64 64),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨Z461,(R Z6902 u16 16),Z461,Z461⟩,⟨(R Z2003 u55 55),(R Z7837 u111 111),(R Z2003 u55 55),(R Z2003 u55 55)⟩,Z3550,(R Z5019 u106 106)⟩,⟨⟨(R Z809 u96 96),Z7120,(R Z809 u96 96),(R Z809 u96 96)⟩,Z2348,Z3861,(R (R Z5282 u87 87) u124 124)⟩,⟨⟨(R u120 Z1221 120),(R (R Z7441 u16 16) u111 111),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2666,Z4388,(R (R (R Z5493 u27 27) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z6749 u16 16),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1764 u106 106),(R Z7711 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R (R Z3232 u55 55) u64 64),(R (R Z4884 u78 78) u115 115)⟩,⟨⟨Z546,(R Z6958 u64 64),Z546,Z546⟩,Z2140,Z3635,(R (R (R Z5091 u27 27) u91 91) u103 103)⟩,⟨⟨(R (R Z966 u87 87) u115 115),(R Z7144 u64 64),(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,Z2406,Z3884,Z5331⟩,⟨⟨Z1335,(R (R Z7460 u16 16) u64 64),Z1335,Z1335⟩,(R u53 Z2763 53),(R Z4609 u124 124),(R (R Z5539 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5706 u124 124) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1471 u13 13) u30 30),(R Z7521 u64 64),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,(R u121 Z2933 121),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R Z329 u103 103),Z6830,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u68 Z1854 68),(R Z7759 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3384,Z4950⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z7021 u64 64),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,Z2230,Z3725,(R Z5164 u127 127)⟩,⟨⟨(R u68 Z1013 68),(R Z7252 u30 30),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R Z2480 u16 16) u64 64),Z4166,(R (R (R Z5443 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5782 u106 106) u115 115) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1557 32),(R Z7647 u30 30),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2977 121),(R (R (R Z4811 u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z373 68),(R Z6855 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1950,(R Z7793 u64 64),Z1950,Z1950⟩,Z3458,Z5000⟩,⟨⟨(R u77 Z732 77),(R Z7078 u16 16),(R u77 Z732 77),(R u77 Z732 77)⟩,Z2267,Z3787,(R Z5223 u87 87)⟩,⟨⟨(R (R Z1125 u85 85) u118 118),(R (R Z7424 u16 16) u30 30),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,Z2560,Z4306,(R (R (R Z5467 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6719,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u65 Z1700 65),(R Z7689 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4853 u78 78) u103 103)⟩,⟨⟨(R Z490 u106 106),(R Z6933 u16 16),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z2039,(R (R Z7847 u64 64) u111 111),Z2039,Z2039⟩,Z3589,(R Z5024 u115 115)⟩,⟨⟨(R u65 Z851 65),(R Z7125 u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2362,Z3868,(R (R Z5305 u87 87) u115 115)⟩,⟨⟨(R u57 Z1254 57),(R (R Z7445 u16 16) u30 30),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u120 Z2705 120),(R Z4476 u106 106),(R (R (R Z5498 u27 27) u91 91) u127 127)⟩⟩,⟨⟨⟨Z228,Z6757,Z228,Z228⟩,⟨Z1788,(R Z7726 u64 64),Z1788,Z1788⟩,(R Z3237 u55 55),(R (R Z4901 u78 78) u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z6981 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,Z2154,Z3647,(R (R Z5096 u27 27) u91 91)⟩,⟨⟨(R u4 Z976 4),(R Z7191 u16 16),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2410,(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z5379 u106 106) u124 124)⟩,⟨⟨Z1339,(R Z7468 u16 16),Z1339,Z1339⟩,(R u120 (R u119 Z2893 119) 120),(R Z4663 u124 124),(R (R Z5550 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5715 u103 103) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z7577 u64 64),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R u121 Z2944 121),(R (R (R (R Z4769 u27 27) u78 78) u87 87) u91 91)⟩,⟨⟨Z334,Z6835,Z334,Z334⟩,⟨(R u68 Z1862 68),(R (R Z7765 u30 30) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3413,(R (R (R Z4955 u27 27) u91 91) u103 103)⟩,⟨⟨Z670,(R Z7030 u64 64),Z670,Z670⟩,(R Z2238 u111 111),Z3732,(R (R Z5198 u87 87) u106 106)⟩,⟨⟨(R u53 Z1032 53),Z7261,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2494,Z4182,(R (R Z5448 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5808 u115 115) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1568,Z7656,Z1568,Z1568⟩,(R u57 Z3000 57),(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R u1 Z389 1),(R Z6878 u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1968,Z7819,Z1968,Z1968⟩,Z3491,(R Z5005 u103 103)⟩,⟨⟨(R u77 Z742 77),Z7095,(R u77 Z742 77),(R u77 Z742 77)⟩,(R (R Z2289 u106 106) u124 124),Z3806,(R (R (R Z5258 u87 87) u103 103) u106 106)⟩,⟨⟨Z1135,(R (R Z7431 u16 16) u111 111),Z1135,Z1135⟩,Z2600,(R (R (R Z4349 u27 27) u91 91) u115 115),(R (R Z5474 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6725,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1735,(R (R Z7694 u30 30) u111 111),Z1735,Z1735⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4859 u78 78) u106 106)⟩,⟨⟨Z515,(R Z6937 u16 16),Z515,Z515⟩,(R u120 Z2073 120),Z3595,(R Z5041 u127 127)⟩,⟨⟨Z885,(R Z7132 u30 30),Z885,Z885⟩,Z2366,Z3876,(R (R (R Z5317 u27 27) u91 91) u106 106)⟩,⟨⟨Z1291,(R (R (R Z7450 u16 16) u30 30) u111 111),Z1291,Z1291⟩,(R u53 Z2732 53),(R Z4528 u103 103),(R (R (R Z5506 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨Z251,(R (R Z6783 u16 16) u30 30),Z251,Z251⟩,⟨Z1818,(R Z7732 u64 64),Z1818,Z1818⟩,Z3337,Z4912⟩,⟨⟨(R u68 Z577 68),(R Z6991 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z2161,Z3689,(R Z5105 u106 106)⟩,⟨⟨(R u4 Z984 4),(R Z7198 u16 16),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2420,(R Z4056 u87 87),(R Z5389 u127 127)⟩,⟨⟨Z1409,(R Z7475 u16 16),Z1409,Z1409⟩,(R u120 Z2903 120),(R (R Z4698 u115 115) u124 124),(R (R Z5653 u103 103) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15786 ok15786)
