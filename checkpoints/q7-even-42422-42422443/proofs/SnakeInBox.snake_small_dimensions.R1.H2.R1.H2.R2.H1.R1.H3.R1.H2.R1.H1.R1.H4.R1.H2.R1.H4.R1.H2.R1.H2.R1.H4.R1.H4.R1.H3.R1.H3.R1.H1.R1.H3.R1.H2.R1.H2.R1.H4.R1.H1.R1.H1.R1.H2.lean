import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s33288 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 8265123224305089069100) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 1135020364117508174) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454227497) (lf 846773496901402644) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 1026938369496236078) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595533) (lf 9298240003512342544486) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 972867690203643940) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 98964972961844) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 8855446060660679245876) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048106303450790821912) (lf 124807187660848) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466033208) (lf 936852088397889584) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228046863) (lf 1135033558861054054) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 7896134317226884448332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818520) (lf 990910674673270796) (lf 193520556818520) (lf 193520556818520)) (lf 3490079))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 837768490630152238) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 1135030259721961556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909387) (lf 846761402407534614) (lf 909387) (lf 909387))) (node (node (lf 3020038157) (lf 94566926155820) (lf 3020038157) (lf 3020038157)) (node (lf 3959840803) (lf 1080989262411497518) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 1044959917650018318) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 882806692772347960) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 963882479369502796) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 918836586618650682) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350219) (lf 124809335324742) (lf 122610379350219) (lf 122610379350219)) (node (lf 139104664395965) (lf 882808893406216248) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2617548835) (lf 1035922479140683820) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 8265105227498765598796) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890896033) (lf 882793497424855054) (lf 123709890896033) (lf 123709890896033)) (lf 3522861))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 103915460059277) (lf 1035930175722176558) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644899552838074382) (lf 8855446079352376918102) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986468854513834) (lf 738678310154043418) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 927820697673220230) (lf 113254932529157) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11363716797751741530132) (lf 837768494790950964) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308436063486509076) (lf 1022439171270885398) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 679987) (lf 972881983854805054) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1135020364721520718) (lf 12416393367) (lf 12416393367)) (node (lf 1135011022429913260) (lf 1080966172667183162) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1135030266232520908) (lf 8190993956846249820172) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3514795) (lf 1044939579771912254) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 8043618180232095678508) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 9298239989218691383372) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 846777894545326094) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113))) (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 981897974504865838) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 8486529214475047567450) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 990888685379911706) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 8926461998) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 963869282075836468) (lf 12819308723) (lf 12819308723)) (node (lf 122609976533143) (lf 124809066578008) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 846773497975144484) (lf 8389566517) (lf 8389566517))) (node (node (lf 102264984453258) (lf 1080983766262743130) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 6376054863) (lf 999887087602483212) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 8191246189211708604484) (lf 3195157) (lf 3195157))) (node (node (lf 15503515811) (lf 8412643133699505373228) (lf 15503515811) (lf 15503515811)) (node (lf 6107521091) (lf 8412697195586731589710) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798918) (lf 720658413683654676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 981879284820557868) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 117655797940308) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205353373736) (lf 846777894947979284) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5033385995) (lf 3391869) (lf 5033385995) (lf 5033385995)) (node (lf 7583703085) (lf 1135024762163740718) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573265) (lf 1022425976460066828) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 999890387479543846) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 102263507550266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 1035926878395613236) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 124809335144496) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 1044938479454978096) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580033433614) (lf 131950456012912) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 918844288368394372) (lf 8855365009061525962828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212121) (lf 720658413281001486) (lf 123710025212121) (lf 123710025212121)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1008905279020367918) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1135032458745249876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 614443) (lf 855771900197453846) (lf 614443) (lf 614443))) (node (node (lf 112711552868493) (lf 1008900883457245228) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 126451891093550) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 1022425976996937748) (lf 14698602707) (lf 14698602707)) (node (lf 16175145137) (lf 999900283084193848) (lf 16175145137) (lf 16175145137))) (node (node (lf 14429659287) (lf 112159112495180) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221098) (lf 8043708259921224646714) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733373595) (lf 124809335406672) (lf 121510733373595) (lf 121510733373595)) (node (lf 1827007) (lf 7969849224932702535736) (lf 1827007) (lf 1827007))) (node (node (lf 11476967587) (lf 6862999537914772619308) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 9298122895628379537484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101206689) (lf 999887087736700942) (lf 15101206689) (lf 15101206689)) (lf 3457327))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 927853678659469358) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945543) (lf 8855464093750886432854) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194637) (lf 103364831690778) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 5637521415) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 7896125296833490157620) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1022435873004388378) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 120959433703492) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 131948912214021) (lf 14563877013) (lf 14563877013)) (node (lf 516155) (lf 8265105217603160948794) (lf 516155) (lf 516155)) (node (lf 138553297944780) (lf 990873291277369356) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211529) (lf 999917877149286488) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 8855274919476792344620) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270279) (lf 1008919572671791182) (lf 14564270279) (lf 14564270279)) (node (lf 130307766132901) (lf 7231979438893234110478) (lf 130307766132901) (lf 130307766132901)) (lf 3440955))) (node (node (node (lf 1646727) (lf 3539313) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 113257751363630) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1080983765390327898) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 7969849208440028119066) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 138546786975751) (lf 1204243) (lf 1204243)) (node (lf 12819308695) (lf 1080962874132299828) (lf 12819308695) (lf 12819308695)) (node (lf 999917878962077846) (lf 1022408385884373028) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980549861) (lf 846773498109362214) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983751221386) (lf 1135026961791287386) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 9298167921729048674362) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 6789194529629104635916) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 990910678431367236) (lf 3211543) (lf 3211543))) (node (node (lf 3825541159) (lf 963864884029325356) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 8412724217184495861838) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 990876590349172756) (lf 128108608413863) (lf 128108608413863)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 9298167914032467279916) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 1035947767908483156) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461608) (lf 7969849205141493235732) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 97318323159184) (lf 1080983764853276718) (lf 97318323159184) (lf 97318323159184)) (node (lf 132505178579089) (lf 1022439170599796748) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 882802294725836848) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704458261) (lf 1035930175722176519) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909034) (lf 7600977394952135344186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123159866572952) (lf 1044959920468590648) (lf 123159866572952) (lf 123159866572952)) (node (lf 208915598884980) (lf 990899681972748336) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1288081174635397134) (lf 810742494416715820) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1026932878649892996) (lf 981896874993287244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025179297) (lf 720660612304289806) (lf 123710025179297) (lf 123710025179297)) (lf 3162407))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 11068532859376786292772) (lf 1135006070465789998) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784583) (lf 131949449314388) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 120957017702422) (lf 1941707) (lf 1941707))) (node (node (lf 918828891447050372) (lf 1080958477629521964) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466531) (lf 138546787581998) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 124809334915092) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 114361827065936) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 963883579015348302) (lf 1677910037) (lf 1677910037)) (node (lf 855786745484361882) (lf 8855364999165921312826) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 1022439175700070488) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1974497) (lf 990906279579484216) (lf 1974497) (lf 1974497))) (node (node (lf 1351717) (lf 8412526040109193527340) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 9298140910026889052236) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 846767998940528654) (lf 811075) (lf 811075)) (lf 3309873))) (node (node (node (lf 598023) (lf 3309929) (lf 598023) (lf 598023)) (node (lf 130304812884133) (lf 1008918473160097838) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 1035945570093285462) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693613) (lf 936836693758705690) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 123154228576302) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 918833288083767348) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 124805711134758) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 134155586912434) (lf 120960239009872) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1269787) (lf 138547391594580) (lf 1269787) (lf 1269787)) (node (lf 4228325425) (lf 963872582892437562) (lf 4228325425) (lf 4228325425)) (node (lf 53332690034767) (lf 747685508469276684) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 7969930293024530235454) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 918828887621337132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 1135020364117213262) (lf 15638012101) (lf 15638012101)) (node (lf 134706081079493) (lf 8191210130727875624974) (lf 134706081079493) (lf 134706081079493)) (lf 3350935))) (node (node (node (lf 1646725) (lf 3506547) (lf 1646725) (lf 1646725)) (node (lf 91276186993368266130636814) (lf 123151745450030) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 1026943868396666976) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 8191291202118238208026) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 98964972666932) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 8855401024664405458996) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882133) (lf 124809335046180) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 7231952435987167510576) (lf 8121147495) (lf 8121147495))) (node (node (lf 19059130380) (lf 123154362990688) (lf 19059130380) (lf 19059130380)) (node (lf 55530236715075) (lf 9298185936127558189114) (lf 55530236715075) (lf 55530236715075)) (node (lf 122610245099727) (lf 990888684440387596) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 999920076843630662) (lf 3326231) (lf 3326231))) (node (node (lf 7046766629) (lf 1080958476085788716) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 8855464089352839921742) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 103364831641620) (lf 1908841) (lf 1908841)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 8855473077860397006892) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 1026943867054456916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992018976014504) (lf 8191291198819703324692) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476885643) (lf 94561087356935) (lf 11476885643) (lf 11476885643)) (node (lf 131953274978448) (lf 1080987063388209198) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855378520966094717072) (lf 1022425976594284558) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074449) (lf 999895885037682736) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83572884127876) (lf 1080966174210916410) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124557991190806554) (lf 8265060181606887161914) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844702937114) (lf 1022425980218163268) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549821) (lf 8191327243009885143088) (lf 16980549821) (lf 16980549821))) (node (node (lf 15033704592) (lf 963864884029014060) (lf 15033704592) (lf 15033704592)) (node (lf 98531217785703672605851654) (lf 1080976068271833164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 792721504877281294) (lf 123709890961617) (lf 123709890961617)) (lf 3391789))) (node (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 103915728511147) (lf 963872580610506798) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 8855419057754612645974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 846773497035620374) (lf 1958059) (lf 1958059))) (node (node (lf 5301739535) (lf 102263507337262) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 8043618184630142189620) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623812) (lf 1022408384944848918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974931) (lf 127555966599272) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 1080977169192976462) (lf 5972893717) (lf 5972893717)) (node (lf 139100905971885) (lf 981886979388637242) (lf 139100905971885) (lf 139100905971885)) (node (lf 999919527894007962) (lf 720654015100207116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 936853188714823742) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 7527109346167288709164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 9298167931624653324364) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 7010555459613533536270) (lf 1859747) (lf 1859747)) (lf 3391797))) (node (node (node (lf 335897) (lf 3539307) (lf 335897) (lf 335897)) (node (lf 8707709976289488486564) (lf 112158239719470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 8412724223781565628506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 1044923084815794202) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 126450682675207) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 8265069185507607035956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 124807321747518) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131093) (lf 122060555944030) (lf 8121131093) (lf 8121131093))) (node (node (lf 3959644179) (lf 117656804851798) (lf 3959644179) (lf 3959644179)) (node (lf 175926021652528) (lf 8486484160886587736122) (lf 175926021652528) (lf 175926021652528)) (node (lf 6510338127) (lf 855771899526365196) (lf 6510338127) (lf 6510338127)) (node (lf 3326221) (lf 999920076306759742) (lf 3326221) (lf 3326221))) (node (node (lf 10847144904496058220550) (lf 8855355984270085161004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 8486466157483194499150) (lf 1663051) (lf 1663051)) (node (lf 8707908163813707907236) (lf 990900779202691086) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473729))) (node (node (node (lf 1384601) (lf 3424633) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 8053751854) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901283135817486237712) (lf 9298240000213807661152) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927727) (lf 792723705108496420) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 1008905281503756340) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 8486484157588052852788) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526426865737) (lf 936839988602601510) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440164409) (lf 8560118009296671146032) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6375563287) (lf 125353252028516) (lf 6375563287) (lf 6375563287)) (node (lf 55530505183301) (lf 1080966173204283450) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708973774) (lf 7674701295563557027852) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 999920078051590232) (lf 3490077) (lf 3490077))) (node (node (lf 11342766245) (lf 8412679162496524402732) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 1035941172046774350) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642343) (lf 120957017686036) (lf 66528037642343) (lf 66528037642343)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 8412697176895033917484) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 981902372551442516) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66527500738633) (lf 7010555462912068419604) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 1035945568885194798) (lf 3288719401) (lf 3288719401)) (node (lf 114912858316945) (lf 1135033558257041510) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958119) (lf 999889287967916068) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 98965107179572) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 1008905280631341108) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297584074776) (lf 936845486160740400) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496542763149099064) (lf 972880885416919088) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375530511) (lf 131949449314309) (lf 6375530511) (lf 6375530511)) (node (lf 97926681115941660810297348) (lf 8043708269816829296716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818512) (lf 999920072951316492) (lf 193520556818512) (lf 193520556818512)) (lf 3522847))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 98961684070446) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 1035953265466703956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909355) (lf 990876590483390486) (lf 909355) (lf 909355))) (node (node (lf 5167751181) (lf 981879285692973100) (lf 5167751181) (lf 5167751181)) (node (lf 3959840787) (lf 125352379449390) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 124805308383252) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 936849888300892216) (lf 16175177937) (lf 16175177937))) (node (node (lf 10256777027746147745798) (lf 981896877879017548) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 9298077849736501100602) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 1022439174492110918) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139544861982818492) (lf 972880885953790008) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2885984291) (lf 1080958476085477420) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 8486466156383682871372) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101304993) (lf 936836692953399310) (lf 15101304993) (lf 15101304993)) (lf 3359023))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 1080966172666970158) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 1008923972329013334) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 747685509408800794) (lf 1941613) (lf 1941613))) (node (node (lf 113259362508934) (lf 113258623778862) (lf 113259362508934) (lf 113259362508934)) (node (lf 11363716797751741415444) (lf 9297996781644673400884) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1761367) (lf 124805308432410) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 120959031050302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877015) (lf 117656670355540) (lf 14563877015) (lf 14563877015)) (node (lf 138551150149804) (lf 102262635135034) (lf 138551150149804) (lf 138551150149804)) (node (lf 123160135155916) (lf 846758103201513484) (lf 123160135155916) (lf 123160135155916)) (node (lf 3547567) (lf 120959433932868) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 8264979109117012951084) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 1135019264605880396) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076771388835266596) (lf 990893082621181966) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 26941189349415) (lf 1026933971449659438) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 9298185953719744233562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 990893083426488346) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 8053440519) (lf 14027071633) (lf 14027071633)) (node (lf 12416606375) (lf 981883680853753908) (lf 12416606375) (lf 12416606375)) (node (lf 999917878962176198) (lf 15235514528) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 7852564565) (lf 7674638258362913259556) (lf 7852564565) (lf 7852564565))) (node (node (lf 119857170497674) (lf 119854821228549) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756520526) (lf 1044923083876270092) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277077) (lf 7969930296323065118788) (lf 3277077) (lf 3277077))) (node (node (lf 1035920284480454790) (lf 8855364991469339918380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107521035) (lf 8486484171881704013902) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798886) (lf 846759203250028564) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 8412724198492798189612) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 1135024762163740756) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404901) (lf 7010591491709087449108) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 1008926169741606958) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 1022431474018287628) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 828759099197292592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 963872580610506759) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1080962874669400116) (lf 12416622745) (lf 12416622745)) (node (lf 123159866687640) (lf 103366441852984) (lf 123159866687640) (lf 123159866687640)) (node (lf 2072701) (lf 7969849220534656024624) (lf 2072701) (lf 2072701))) (node (node (lf 1288081172219478030) (lf 1135039055815114757) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 8412634141899923931268) (lf 927853681478058060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321437) (lf 846759202847375374) (lf 15101321437) (lf 15101321437)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1035926877187244078) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1080990361923141716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133264657432618) (lf 882793497961725974) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 774698310208405636) (lf 1026915281966759980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 1135033558256893998) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 936830092997951508) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 1044936279357980728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429642899) (lf 112158239719431) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844221082) (lf 8265069188806141919290) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 1022439175163199568) (lf 122610245066907) (lf 122610245066907)) (node (lf 15973728446) (lf 990896383974686776) (lf 15973728446) (lf 15973728446))) (node (node (lf 11476983971) (lf 7600869300864496861228) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 8265123241897275113548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8302034753247350751392) (lf 1044923084010487822) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522863))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 130304812916909) (lf 112155823800366) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 1026938370838528086) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 855771900465889306) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 117656670355502) (lf 5435957263) (lf 5435957263)) (node (lf 134702859493557) (lf 8043699249423435006004) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 124809334964250) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 999906880153960516) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 131950321729620) (lf 12416458905) (lf 12416458905)) (node (lf 516143) (lf 8412679170193105797178) (lf 516143) (lf 516143)) (node (lf 138553499295948) (lf 846759202713157644) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227913) (lf 122060556173406) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 837764096744439852) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 1035941170838667342) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644037) (lf 7674701296663068655630) (lf 134705812644037) (lf 134705812644037)) (lf 3473723))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 1135020364117164078) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 9298239996915272777818) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 990896381961420826) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 138547525812270) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 98964100251700) (lf 12416508055) (lf 12416508055)) (node (lf 999917328870719638) (lf 1022413883442593828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549813) (lf 990888686185218086) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 1080987064797626464) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161633475) (lf 8486529196882861523002) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 846773496364531724) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227927) (lf 8560262135479863541828) (lf 3227927) (lf 3227927))) (node (node (lf 7046766631) (lf 981879282807242796) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 8855446074954330406990) (lf 13758980235) (lf 13758980235)) (node (lf 1071984270166999238) (lf 747685509006147604) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 3154468899) (lf 8855464070661142249516) (lf 3154468899) (lf 3154468899)) (node (lf 114912724033677) (lf 1080983764853276756) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 7674728321559367811092) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403045515) (lf 3539325) (lf 10403045515) (lf 10403045515)) (node (lf 131953275011240) (lf 119854821228590) (lf 131953275011240) (lf 131953275011240)) (node (lf 132506252353681) (lf 124805308334094) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 936845490254381104) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5704687637) (lf 1080966172666970117) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751532957909018) (lf 918836584202731578) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 124809066807384) (lf 1794139) (lf 1794139)) (node (lf 208915598884972) (lf 7969930285327948841008) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10805772432) (lf 837764092583591980) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 1008918473160163404) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 846761401870663694) (lf 15101321425) (lf 15101321425)) (lf 3260711))) (node (node (node (lf 303109) (lf 3375457) (lf 303109) (lf 303109)) (node (lf 11068532859376786292748) (lf 918836583665713198) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523106831) (lf 1135039055815114836) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 999887088273571862) (lf 1941675) (lf 1941675))) (node (node (lf 918828891648401540) (lf 94566926450732) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466515) (lf 7600896326860307644468) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 1022439171136667668) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958547) (lf 118759873577048) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1008919575154917454) (lf 3825410071) (lf 3825410071)) (node (lf 103916399665325) (lf 927843785873408058) (lf 103916399665325) (lf 103916399665325)) (node (lf 999920078253867162) (lf 1044959922616074328) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16913400032) (lf 8191291218610912624696) (lf 16913400032) (lf 16913400032))) (node (node (lf 55528894308389) (lf 8855247897879028072492) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 8412724216084984234060) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 7674593210272011567118) (lf 1876195) (lf 1876195)) (lf 3277107))) (node (node (node (lf 598021) (lf 3359083) (lf 598021) (lf 598021)) (node (lf 130303739076749) (lf 1026932871938015278) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 1080981566367072342) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501005) (lf 972865490777735194) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 125353251864622) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 927840484922605620) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110882003) (lf 124806382223408) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007157) (lf 999913477223727184) (lf 2007157) (lf 2007157))) (node (node (lf 483355) (lf 1026938371845161046) (lf 483355) (lf 483355)) (node (lf 175926021652528) (lf 9298122885732774887482) (lf 175926021652528) (lf 175926021652528)) (node (lf 6510338139) (lf 792721504743063564) (lf 6510338139) (lf 6510338139)) (node (lf 3178765) (lf 990906279982137406) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 8043699245025388494892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335817) (lf 8043744299713359953998) (lf 14564335817) (lf 14564335817)) (node (lf 134705543946405) (lf 7305793436785970806798) (lf 134705543946405) (lf 134705543946405)) (lf 3375425))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 125351037141038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 9298185957018279116896) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 990910675612794906) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422740499) (lf 963869285229969460) (lf 3422740499) (lf 3422740499)) (node (lf 104465954128038) (lf 963869284357554228) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769431) (lf 1044959919126413348) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 7674674293757002055728) (lf 8121147479) (lf 8121147479))) (node (node (lf 156132396138508) (lf 1135030260326170720) (lf 156132396138508) (lf 156132396138508)) (node (lf 46734412128323) (lf 8855473085556978401338) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070935) (lf 7674674273965792755724) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 990910679236673616) (lf 3375389) (lf 3375389))) (node (node (lf 3825606697) (lf 94566053740588) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1026933972792016974) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 855771900063236116) (lf 62129454243941) (lf 62129454243941)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 1080958476622889004) (lf 3959775243) (lf 3959775243)) (node (lf 121509793800333) (lf 1035951066443415636) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 990910675210141716) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 94567060062252) (lf 13624369291) (lf 13624369291)) (node (lf 1080961228892078224) (lf 123153356161070) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966672) (lf 936826794463068174) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194321) (lf 1044931881311469616) (lf 16175194321) (lf 16175194321))) (node (node (lf 810731505810817156) (lf 102263507845178) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559987) (lf 8412634134196832010298) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696388194831515674) (lf 124809335308356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980484317) (lf 999920075367235632) (lf 16980484317) (lf 16980484317))) (node (node (lf 123156108083344) (lf 981879282806931500) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821732469624815622) (lf 112158239785036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 828750301896310798) (lf 15101305049) (lf 15101305049)) (lf 3440941))) (node (node (node (lf 1351813) (lf 3490145) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 981886979388424238) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364581849158054887438) (lf 981902374564741206) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859787) (lf 7010555464011580047382) (lf 1859787) (lf 1859787))) (node (node (lf 5301985295) (lf 102258474074119) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 8264979113515059462196) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 1022425977131155478) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974899) (lf 882809991307231294) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 1080977167783411719) (lf 5973155865) (lf 5973155865)) (node (lf 103916332548268) (lf 1008908577555513402) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709890977997) (lf 7010402336126691033100) (lf 123709890977997) (lf 123709890977997)) (node (lf 3416479) (lf 972881985733853246) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 7600896322462261133356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1026932873280389196) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (lf 3424565))) (node (node (node (lf 598041) (lf 3285391) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 1135019264605519918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 8855446081551400173658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 990882088310046746) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715085) (lf 131950321729582) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 8855364995867386429492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 124807724400708) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 127558114082920) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107389979) (lf 1135024762768031830) (lf 6107389979) (lf 6107389979)) (node (lf 21475295280) (lf 8855419042361449857082) (lf 21475295280) (lf 21475295280)) (node (lf 52232909938767) (lf 936836692819181580) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 1044956072580546622) (lf 3162383) (lf 3162383))) (node (node (lf 10847144907794660253702) (lf 7896134299634698403884) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302231115) (lf 8855401038958056620110) (lf 5302231115) (lf 5302231115)) (node (lf 9003074083391570215076) (lf 990906276760911886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506497))) (node (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 138546787287086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461298487312) (lf 1135030259722158176) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449731119) (lf 828752502127525924) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 8855419039062914973748) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526426865689) (lf 1044959919260631078) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 855787295105073200) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228079631) (lf 125352379449351) (lf 4228079631) (lf 4228079631)) (node (lf 55531042054213) (lf 9298239979323086733370) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 990899679556829196) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 11879653543) (lf 8486466138791496826924) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 9298194954321929224270) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 999887088139354132) (lf 66527500754985) (lf 66527500754985)) (lf 3359055))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 8486484153190006341676) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1008923970718318676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66527500738601) (lf 7674638249566820237332) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 1080981565829988398) (lf 3288719377) (lf 3288719377)) (node (lf 123709085573321) (lf 1135039055815180400) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 103365234393126) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1135006071070359604) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 9298167918430513791028) (lf 8120639513) (lf 8120639513)) (node (lf 123709622509721) (lf 936845487771353136) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 120958896963632) (lf 1024123) (lf 1024123))) (node (node (lf 6375858199) (lf 131950321795184) (lf 6375858199) (lf 6375858199)) (node (lf 97926681115943860034904068) (lf 8265069198701746569292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457315920) (lf 720657313769357326) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 963869282075574318) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1080989262411497556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811083) (lf 792721505414152214) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 981879282806915079) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289668610479358230546) (lf 1135032458745249838) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6107603027) (lf 1022408384810631188) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 972878685319921720) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268893331) (lf 1080976069681348684) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276699) (lf 927843783457488954) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439179) (lf 1044959921408114758) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 120958897029176) (lf 1958111) (lf 1958111))) (node (node (lf 3422871587) (lf 94566053429292) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 8855401037858544992332) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101272273) (lf 972865489972428814) (lf 15101272273) (lf 15101272273)) (lf 3408175))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 102262634922030) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945547) (lf 9298167937122211463254) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194661) (lf 792721505682587674) (lf 7584194661) (lf 7584194661))) (node (node (lf 113259295359110) (lf 113254932529159) (lf 113259295359110) (lf 113259295359110)) (node (lf 101716973740197) (lf 7600977391653600460852) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1022425977399590938) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 999903581619077182) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 123154228576340) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 1135009369000935482) (lf 1564735) (lf 1564735)) (node (lf 138553499295962) (lf 7231790286609372577804) (lf 138553499295962) (lf 138553499295962)) (node (lf 3383707) (lf 120960239239248) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 8412553061706957799468) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 963883575726997582) (lf 13490512069) (lf 13490512069)) (node (lf 134706081112293) (lf 855787292823371790) (lf 134706081112293) (lf 134706081112293)) (lf 3359035))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 34637904994347) (lf 1035941170838618158) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 8855473103149164445786) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 120958896783386) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 138546786975749) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 1008905279020630068) (lf 12416606359) (lf 12416606359)) (node (lf 999917878962176150) (lf 124809469231198) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7852564533) (lf 7674728330355460833316) (lf 7852564533) (lf 7852564533))) (node (node (lf 119859250946194) (lf 119855693889626) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161584323) (lf 8855446063959214129210) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 7674584201973245181964) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326229) (lf 8191291225207982391364) (lf 3326229) (lf 3326229))) (node (node (lf 1384489) (lf 927836089292013612) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 981897976518230094) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563297027211302) (lf 990874391325884436) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1008926169741606996) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789388489) (lf 990893083023835156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 7583703057) (lf 1026940568519524398) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353741) (lf 1022435872064864268) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 103365905481776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3556941843) (lf 1026922978548154426) (lf 3556941843) (lf 3556941843)) (node (lf 101716906541208) (lf 9298239976024551850036) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 936849884207251512) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065756268) (lf 990896383437815856) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1288081174635429910) (lf 1135039056419192944) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 1026930679425286276) (lf 9298086866831360507980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212065) (lf 7305586271203111387150) (lf 123710025212065) (lf 123710025212065)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1080962874132037678) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 126451891093588) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 936836693490270230) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 1026915282100977708) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 131949449314350) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1022431474555158548) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 104466222415934) (lf 16174948529) (lf 16174948529))) (node (node (lf 963853893275631750) (lf 1135019265209892940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855787295844155546) (lf 8412643141396086767674) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 1044959922079203408) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072817) (lf 7674728341350577111096) (lf 2072817) (lf 2072817))) (node (node (lf 12013887651) (lf 8043591158634331406380) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 8486484170782192386124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 6493992582353198022670) (lf 827491) (lf 827491)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 963882476215304238) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606508239) (lf 9298185951520720978006) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389501029) (lf 882793498230161434) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 119855693643822) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025317) (lf 8265060178308352278580) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1022439171539320858) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 936857584882286662) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 131948912214023) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 8486466146488078221370) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 990874390789013516) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7674737351848366751806) (lf 3260681) (lf 3260681))) (node (node (lf 6641602578041397330052) (lf 9297996777246626889772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 1080977167783460942) (lf 14027399365) (lf 14027399365)) (node (lf 134705812644005) (lf 7969849201842958352398) (lf 134705812644005) (lf 134705812644005)) (lf 3506491))) (node (node (node (lf 1253509) (lf 3391859) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 117653516222510) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 1135026961187274842) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 990900780007997466) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812111379) (lf 837768495663366196) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 8043744285419708792884) (lf 12819259559) (lf 12819259559)) (node (lf 1777753) (lf 1022418281489170468) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 990896382766727206) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111373) (lf 1080987064931844192) (lf 1812111373) (lf 1812111373)) (node (lf 8338874188302428700867) (lf 8855464078357723643962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 7231916387398939181068) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 999920076709412932) (lf 3277079) (lf 3277079))) (node (node (lf 3288670245) (lf 1008900880974118956) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1008919574282502222) (lf 13893198019) (lf 13893198019)) (node (lf 1071984270166999206) (lf 792721505279934484) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 1026915281094344748) (lf 3959808043) (lf 3959808043)) (node (lf 130306960662733) (lf 119854821228628) (lf 130306960662733) (lf 130306960662733)) (node (lf 1049465172316979368) (lf 990900779605344276) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 1080961228892078224) (lf 1135026961187029038) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966728) (lf 1022407284896333838) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510795824) (lf 972874287273410608) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840614172431630340) (lf 1080966174076698682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 7896125300132025040954) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696389844703002698) (lf 15235514556) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756268) (lf 990906279042613296) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123156108083344) (lf 918828887084220460) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687948871) (lf 1026932871938080844) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025113761) (lf 990876589946519566) (lf 123710025113761) (lf 123710025113761)) (lf 3309863))) (node (node (node (lf 565253) (lf 3408225) (lf 565253) (lf 565253)) (node (lf 11068532859376786243596) (lf 927843783054671918) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232238784527) (lf 138546787582036) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 1044923084547358742) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 1135001673023848492) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 837768492375031860) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 1044959918052671508) (lf 48933972369429) (lf 48933972369429)) (node (lf 958515) (lf 14765490336) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1026933973664432206) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 9298086856935755857978) (lf 139100906021045) (lf 139100906021045)) (node (lf 999920078253801626) (lf 124809469722718) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 990910677626060856) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 810742498980167724) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 8855446073854818779212) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 990883187016384526) (lf 1892579) (lf 1892579)) (lf 3309875))) (node (node (node (lf 204817) (lf 3391851) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 1035940071326973998) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 9298239994716249522262) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 120957017735194) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 125351036829703) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 7896134304032744914996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 124806919094328) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 120960775880792) (lf 8389599349) (lf 8389599349))) (node (node (lf 745499) (lf 1035945571099918422) (lf 745499) (lf 745499)) (node (lf 21475344440) (lf 8265123232001670463546) (lf 21475344440) (lf 21475344440)) (node (lf 53332690001999) (lf 828750301762093068) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 8191291221909447508030) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 8265105228598277226574) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229124) (lf 7674728318260832927758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408193))) (node (node (node (lf 1384593) (lf 3375481) (lf 1384593) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 126450682986542) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901350691461298487368) (lf 9298194964217533874272) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584210991) (lf 8191327230915257237530) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422773267) (lf 981883683739484212) (lf 3422773267) (lf 3422773267)) (node (lf 104465954128022) (lf 8265123228703135580212) (lf 104465954128022) (lf 104465954128022)) (node (lf 66526963769429) (lf 1022418281623388198) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 7969822198936891752496) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 1135030260460388448) (lf 1812127759) (lf 1812127759)) (node (lf 55530505150531) (lf 1035930176930496570) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070927) (lf 990893082486964236) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 8560262142076933308496) (lf 3391773) (lf 3391773))) (node (node (lf 7046832169) (lf 8043744281021662281772) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 9298185947122674466894) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755045) (lf 936836693356052500) (lf 66527500755045) (lf 66527500755045)) (lf 3375437)))) (node (node (node (node (lf 1597575) (lf 3293529) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 9298239971626505338924) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 1080987063388209236) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 999920073488187412) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 810742499852582956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1135030259721961518) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 1022435872199081998) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194289) (lf 103366442352696) (lf 16175194289) (lf 16175194289))) (node (node (lf 98966046916740) (lf 1135009369605242938) (lf 98966046916740) (lf 98966046916740)) (node (lf 105016045559979) (lf 8486421110491804434490) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825607806998102042) (lf 1022431477910601798) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980484285) (lf 8560289146082511536176) (lf 16980484285) (lf 16980484285))) (node (node (lf 123156108083344) (lf 1008900880973807660) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821735768226848774) (lf 1135019264605585484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 103364831592462) (lf 123709890961569) (lf 123709890961569)) (lf 3457325))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 103915460059301) (lf 1008908577555300398) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 9298140915524447191126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 120958896750614) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723237347941498886) (lf 112159112134702) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 8486340042399976734772) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974708232082422267924) (lf 1022435872735952918) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811091) (lf 891817190561988670) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 113258624122958) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 1026922976333430842) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103053766861) (lf 7305550241306580729868) (lf 139103053766861) (lf 139103053766861)) (node (lf 3449251) (lf 120959031279678) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044227608580) (lf 837764094328520748) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 8855473095452583051340) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 990888684574605326) (lf 57731139018789) (lf 57731139018789)) (lf 3473717))) (node (node (node (lf 598057) (lf 3375473) (lf 598057) (lf 598057)) (node (lf 8707709976289488486540) (lf 113255335444526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 1008926171352268890) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177933) (lf 846773497304055834) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 131950455947310) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 927840487338524724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 124807858618438) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 1044957170078908510) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073868947) (lf 1008926172224684122) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 981886981401952314) (lf 4765294659) (lf 4765294659)) (node (lf 6376087639) (lf 972865489838211084) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 8560289153779092930622) (lf 3244303) (lf 3244303))) (node (node (lf 11342766243) (lf 8043708252224643252268) (lf 11342766243) (lf 11342766243)) (node (lf 6107537483) (lf 963883578008715342) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 8191327224318187470862) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 1646761) (lf 3473785) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 981902372551442478) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 9298240002412830916708) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 103365100175396) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1035926879268028468) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 981883682867068980) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 1022418282294476848) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164312) (lf 882808892869345328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375563279) (lf 1135032459349426276) (lf 6375563279) (lf 6375563279)) (node (lf 55531042086981) (lf 1135009369001230394) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 990900779068473356) (lf 53332690018385) (lf 53332690018385)) (lf 3359007)) (node (node (lf 12416524455) (lf 8855401020266358947884) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1080977168320561230) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 1044923084413141012) (lf 66528037642341) (lf 66528037642341)) (lf 3408207))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 8855419034664868462636) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 1080981565829988436) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642313) (lf 990888684977258516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (node (lf 7583703087) (lf 117655797940270) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353743) (lf 124805308317708) (lf 132506252353743) (lf 132506252353743)) (node (lf 1958095) (lf 855775199403425830) (lf 1958095) (lf 1958095))) (node (node (lf 14161240211) (lf 927843783054671879) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 1026919679140855860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123159866687688) (lf 120958091026480) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007707) (lf 999902483181191216) (lf 1007707) (lf 1007707))) (node (node (lf 6375858191) (lf 131949449314311) (lf 6375858191) (lf 6375858191)) (node (lf 125907840311491) (lf 8486430127586663841868) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520556769360) (lf 7674512145478718750734) (lf 193520556769360) (lf 193520556769360)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 981883680853491758) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132620) (lf 125352379449428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811051) (lf 103364831658006) (lf 811051) (lf 811051))) (node (node (lf 112711552835723) (lf 981879285827190828) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482931) (lf 1080990361923141678) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 1022413882368851988) (lf 6107619411) (lf 6107619411)) (node (lf 16175145169) (lf 120958628397112) (lf 16175145169) (lf 16175145169))) (node (node (lf 118207768879251) (lf 112158239719429) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 7896134307331279798330) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 1022435876628267088) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 999902483718062136) (lf 1958079) (lf 1958079))) (node (node (lf 11208532131) (lf 1135001672419229740) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 963882478497087564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101272225) (lf 120957017636878) (lf 15101272225) (lf 15101272225)) (lf 3440943))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1135009369000722478) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 8486529212276024311894) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 828750302701617178) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 8926167086) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 918833285667848244) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 1022431474957811738) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 1044939577892864062) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 123154362794068) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 8043744288718243676218) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 7674512144379207122956) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178761) (lf 120960776110168) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 8486340038001930223660) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 981897974504915022) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132933) (lf 120958896685070) (lf 130307766132933) (lf 130307766132933)) (lf 3391803))) (node (node (node (lf 1384583) (lf 3506545) (lf 1384583) (lf 1384583)) (node (lf 26941189349391) (lf 1080977167783411758) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 9298194960918998990938) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 1044938477978583066) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 138547391594542) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819308711) (lf 1026919677798547508) (lf 12819308711) (lf 12819308711)) (node (lf 972895731106496662) (lf 127558583844968) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852433461) (lf 8191291207615796346916) (lf 7852433461) (lf 7852433461))) (node (node (lf 119859250946186) (lf 119854821228551) (lf 119859250946186) (lf 119859250946186)) (node (lf 13624729795) (lf 1008908579166224442) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 7674593209172499939340) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 8560226106682844512324) (lf 3162391) (lf 3162391))) (node (node (lf 2751782949) (lf 9298086849239174463532) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 9298140911126400680014) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777095) (lf 720660612706942996) (lf 131407277777095) (lf 131407277777095)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1008900882584829996) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 1026940568519524436) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110461640) (lf 120958896734228) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 91882494582086001678942224) (lf 1035947767908483118) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085556881) (lf 124809334849548) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 855780696961564720) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704425491) (lf 1035930175722176517) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 1135006070466347060) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 124809335210040) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756268) (lf 8191210149419573297200) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1288081174635429902) (lf 138547391594616) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1026932878448541828) (lf 963882476215369804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101321433) (lf 990874390923231246) (lf 15101321433) (lf 15101321433)) (lf 3326245))) (node (node (node (lf 106501) (lf 3277151) (lf 106501) (lf 106501)) (node (lf 11068262641749675245580) (lf 98964099989550) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535523139655) (lf 1135033558256894036) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941731) (lf 972865490509299734) (lf 1941731) (lf 1941731))) (node (node (lf 7527046280383705464964) (lf 1080958477495304236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1532083) (lf 1135039055815114798) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 1022435872601735188) (lf 14698569923) (lf 14698569923)) (node (lf 8892402629997261095088) (lf 107764757299268) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 113258623828046) (lf 1253401) (lf 1253401)) (node (lf 846779546229620890) (lf 8486430117691059191866) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 124809335472216) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072801) (lf 990899682509619256) (lf 2072801) (lf 2072801))) (node (node (lf 8338730055520019054755) (lf 8264952087519248678956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 981896877006602316) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 7674584203072756809742) (lf 843875) (lf 843875)) (lf 3260721))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 981896874993221678) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945487) (lf 8855473100950141190230) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693645) (lf 891800697484918810) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 119852807602183) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025301) (lf 8855355988668131672116) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 124805576917028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 999907979665588294) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 8926462036) (lf 14564139161) (lf 14564139161)) (node (lf 1564859) (lf 8855401027962940342330) (lf 1564859) (lf 1564859)) (node (lf 53332690034775) (lf 990876589812301836) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 8191246185913173721150) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 7600977387255553949740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 113257751412814) (lf 14564270277) (lf 14564270277)) (node (lf 128108474179749) (lf 990896381156114446) (lf 128108474179749) (lf 128108474179749)) (lf 3522875))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 119852807913518) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412305) (lf 8855464099248444571744) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 990906277566218266) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 927840488210939956) (lf 3422724115) (lf 3422724115)) (node (lf 12819259543) (lf 8265105214304626065460) (lf 12819259543) (lf 12819259543)) (node (lf 53332287348821) (lf 936838889090973732) (lf 53332287348821) (lf 53332287348821)) (node (lf 138554908639412) (lf 846777896827027504) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 19059130388) (lf 123154228772960) (lf 19059130388) (lf 19059130388)) (node (lf 1613893) (lf 1026922977675739194) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 7674638245168773726220) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 990906280519008326) (lf 3293463) (lf 3293463))) (node (node (lf 3825541157) (lf 1026915279752036396) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 9298167932724164952142) (lf 14698537163) (lf 14698537163)) (node (lf 1071983720075411622) (lf 828750302298963988) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 3154468875) (lf 9298185928430976794668) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301325) (lf 1135026961187029076) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110232232) (lf 990906277163565076) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624270987) (lf 94566925844524) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011216) (lf 1026943867054456878) (lf 131953275011216) (lf 131953275011216)) (node (lf 8265082710607389065360) (lf 1022418280012775438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312604388730732592) (lf 120958091526192) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 1080966172666970119) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104749883086422042) (lf 8043699252721969889338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844703002650) (lf 936853182742134846) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980549853) (lf 990910677089189936) (lf 16980549853) (lf 16980549853))) (node (node (lf 15033704600) (lf 94563637510188) (lf 15033704600) (lf 15033704600)) (node (lf 98530627489893313900199942) (lf 1035940071327039564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321377) (lf 738678309348737038) (lf 15101321377) (lf 15101321377)) (lf 3375405))) (node (node (node (lf 1155205) (lf 3440993) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 102260219002926) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 8265123247394833252438) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 7674584207470803320854) (lf 1958091) (lf 1958091))) (node (node (lf 3154255887) (lf 98964972404782) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 7896044232040197341236) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 124805308399638) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 122058408460382) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 1080977167783411717) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021037) (lf 963872580610719802) (lf 139100906021037) (lf 139100906021037)) (node (lf 990912328639266970) (lf 127558584336488) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 999920075904106552) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 9297969755648862617644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1008918474770874444) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 846773496498749454) (lf 1859779) (lf 1859779)) (lf 3375413))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 6936768500368374268044) (lf 1080976068271767598) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491791) (lf 1135024762164019286) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 999887088542007322) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 126452763508782) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 8043708256622689763380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 15235252384) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 999917875270238296) (lf 8121131109) (lf 8121131109))) (node (node (lf 6107389979) (lf 1080981567239487574) (lf 6107389979) (lf 6107389979)) (node (lf 21475344432) (lf 8412697184591615311930) (lf 21475344432) (lf 21475344432)) (node (lf 6510338135) (lf 103364831576076) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 990910678028714046) (lf 3244301) (lf 3244301))) (node (node (lf 10846892702916925472774) (lf 8412634126500250615852) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 8412679181188222074958) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229092) (lf 8191237152325639897102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440961))) (node (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 131948912214062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 1080987063925211232) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 999920073890840602) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 981883683873701940) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 8412697181293080428596) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287332377) (lf 1022425978204897318) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528440295481) (lf 990893084902883376) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 4228079639) (lf 1080989263820882020) (lf 4228079639) (lf 4228079639)) (node (lf 55531042021443) (lf 9298194943326812946490) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967038159) (lf 120958896668684) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 999920077514719312) (lf 3440925) (lf 3440925))) (node (node (lf 7046897705) (lf 8265105209906579554348) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 8855473096552094679118) (lf 1679437) (lf 1679437)) (node (lf 57731273498665) (lf 972865490375082004) (lf 57731273498665) (lf 57731273498665)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3342681) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1135001672419835948) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629901) (lf 123153356161108) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 720660612841160726) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 837764097616855084) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1035953265466703918) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 124809334865934) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177961) (lf 855785095008075832) (lf 16175177961) (lf 16175177961))) (node (node (lf 98966248267908) (lf 112159112200268) (lf 98966248267908) (lf 98966248267908)) (node (lf 105016045559963) (lf 8855355991966666555450) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350227) (lf 1022435875957178438) (lf 122610379350227) (lf 122610379350227)) (node (lf 16980353213) (lf 855787295641944120) (lf 16980353213) (lf 16980353213))) (node (node (lf 1335331) (lf 1026915279751725100) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 8043744298613848326220) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101305041) (lf 855771899660582926) (lf 15101305041) (lf 15101305041)) (lf 3506477))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1026922976333217838) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 8486511197877514797142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1663147) (lf 990896381692985366) (lf 1663147) (lf 1663147))) (node (node (lf 79174434898054) (lf 112155286683655) (lf 79174434898054) (lf 79174434898054)) (node (lf 11363716797751741530148) (lf 8855274923874838855732) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12544308434414017740820) (lf 124809334931478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811059) (lf 936853186835775550) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 113258758340686) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198956) (lf 1035930175722389562) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218701) (lf 7674485122781442850828) (lf 139103322218701) (lf 139103322218701)) (node (lf 3482023) (lf 999903583498125374) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499043) (lf 7896044227642150830124) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 1080976068808933452) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280644) (lf 8560081961807954444302) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522869))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 963883575726948398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 9298167939321234718810) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 7969786158045244817434) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 8053440517) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 9298086853637220974644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631447) (lf 124808529707088) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 7674593222366639472676) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 1008926172358901850) (lf 120409073868939) (lf 120409073868939)) (node (lf 5033730115) (lf 9298140900131284402234) (lf 5033730115) (lf 5033730115)) (node (lf 6376087631) (lf 120957017620492) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 7674737355146901635140) (lf 3178773) (lf 3178773))) (node (node (lf 15503532199) (lf 8265069181109560524844) (lf 15503532199) (lf 15503532199)) (node (lf 6107553867) (lf 9298122896727891165262) (lf 6107553867) (lf 6107553867)) (node (lf 57731273252903) (lf 999920073085534222) (lf 57731273252903) (lf 57731273252903)) (lf 3547567))) (node (node (node (lf 7379454317793767374980) (lf 3506553) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719405) (lf 1008923970718318638) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573325) (lf 1135032458745413732) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974511) (lf 855774099891798052) (lf 1974511) (lf 1974511))) (node (node (lf 10403111059) (lf 1080962875541815348) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 8412724202890844700724) (lf 8120639541) (lf 8120639541)) (node (lf 103971162662587912732344344) (lf 103365904982064) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164280) (lf 891816092124102704) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375858203) (lf 1080990363332509798) (lf 6375858203) (lf 6375858203)) (node (lf 97926090784102505085681668) (lf 927853679062138956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 990906276626694156) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408159)) (node (node (lf 15637749927) (lf 963864886311043116) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 9298239990318203011150) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227529) (lf 990882087907393556) (lf 62129454227529) (lf 62129454227529)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p33288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca41a590908e7710fc58787a30aea2b742b48b030e5a2c2c23687a30ad22c0c21f8b0f20c6160c41c873f10c620d439d87f710661d143fd873d0ae62bcc2ba8add0ce61fe4568853d1ef626d432590249ef70cdc39187250d8a19023fcc6731ef640bc58489b50b6a1a0c7f2473d887e2c3c3d1857515ba15a458190630cce196c334909915a22c2c4da9073205d1c364458834887f425c84a843f0f4615a4581857515ba4264321862d0e0a418c39e8b0b0ff22b443318b070dba1c34429d07111111fe63d1857315e615d456e85691606418c1ed88530e8a1fec21c8f7b07261fe458448538f4615a458190631066160a3fcc5eb0be21a4442e87450ff610f405d8a2e8e7b1e8c2b48b030aea2b7484c86430c5a1c142b98af320c6197c32e8659136a2b4458383db0b5a1b743868887111a223c3a2873d0e7e1fec42988450ff210e47bd862b08060e4c584822b0b8217c42f5509988da119c585865d15a142563d1857315e615d456e89030b6a16dc3668b09075a0e5439483310a46348221fd0970f4615cc579857515ba15a45819063145e02ec84a86410cfe1a0c5858b090c8e11b41ca843f0ff61d1442e82870d29425638287a30aea2b742b48b0320c60f641f48ad10ca6119c38990950879425e3d1857515ba19ec5175095910e22543fd5093872a1782848c71f1d85423e308908d840e0c32845c3e508413dfe7be832f1efe0ad415b9048a1131d3402f4f7d8c7e088c1128f7ca10f081430b485590aa222c3fe47c390621f0a841c5e90c2942063a2879690af215c31550458d9e0ad415b90450a711e8e3d190830b460d3c83190811d894216257802aa1070d3c8318f5921030d2c517507f8e76222283ec4690d2941ee8218640a01b225441047a3a0c61e8c8069063032e1c7c76c50798146065c6b05077844a057c197507580ee01ec0ca50738fee41c639d88350b05419e05d8adca01b40341a2883aa01b2c3c80690631206419c3998727145e41bc4da821f0cbe065c72b8ce502aa190457e83ef07ea2b7406280bb1b5141be382865504fe1c4c836c35720d7222444587d4a0d31a047f2500da01a20ee399867f0e551d063a0883aa0cf418c0cb8ec4a01b0c7c83187a3832e3ada285c1971db1141e283807b0a150a5e80687a285270a5c03a8292a0c741948318af30d0e158456e50638a9a240c8318afd0952419431b86870cfe14e42988add1616057c2ac80c5160614ec5688469145e1a1c56e80bb0e4e167c1a58dcaa0cb153482f50638a9a157c56e90618d0e417e1a7872aa0bb0fc41f6802aa0b70e94231845901b202fa2f2c5af0bc941662da8685074a17ba82bc3e5204d41560ff81f90bad414e2da85b903c541463a288530c55413e3158887112a214a414c741105141360aa85189047222c411504ba01a1c4a824c3f52089411e04d815d208b0fcc015504387d60f9c0155041804e058a81fc6d1207b026c1b58107005540ee04f825aa0730a2434950378b6e16e40155035855e0cc2819c88f206321943fc502f8c9611a41ed80a3080540b6232845ea0571a4c814c8891116217a813c66b1fc940961448694a047198c32047ab8b6619947f247438e861eaa810c20f050209ca808d0110a313e2e7c5862aa03f18ac413886510ad40764268745110e406e32390198e0a1c3280bc14f0619405610a828704e5404e28b90118e26403e410900d912a221a3d4c8650f51402e06280c3003e01cc096500981ee046a3a6c85b0e99401e15986d102060bd2802c36107510b7e01d81f9034e074216ac2d50d920b7a801c0e1033902ae01b82490155400625485329fff03f407d86d09ffb0aa41944ffb854e0bd208bc039054e0acc08b44d389a61b42766c3b5077e3b327fcc6ed05b13fde0d381ce9feb0b6416a86ed040a18527f9c04f06ce0f941d34ff1809a08740f14fef9d7a0edc7634fed8cc619743094feb99ba0ecc66f445388a60d9c1d34fe9864e06ac1134fe7878a0f1c2104fe5843e19027f1c6851fc30f943204fdf809a07f403f4fdd81f2045a7edc0f9028e045a7ecc3e90c813f5e0a581929fab0f1c224849c9fa71a9c24f4fd1809e0f2c03f4fcf8e523b727e6c7291bf53f2e3948e989f9316d43684fc7849e1e1a7e2c787015a3f0e33582588f0f00dc0554009910a1e1a003c14b0335000600480070002017c1cb87470fd7220c3f547c78f8e222c3bf4fc18e0a1f143e687450e82221c41485170a321acc38ac61d0e293efe1a680bb031d3ef6360851a9f77087c12f8259065e023406e80ac9f7303dc08e4f9f8ace3e7a7dbc8950f89126e44a8832892b125403b849a8333066429c4fb588ce160a7d9c27f06ad3ec615482dc9f5f13bc2bf45d58b6617527d6c1b104fa08c27d5c21106293ea61ab87dd8e861f727d3c15b06313e9615786d09f470e1c0154fa1895215c47cfc3ef0a613e7625485711f370fbc29c470f8dc219543874f99855e0ca27c8c3130d6a3e427cbc88b0f8d3e5614f83109f270bfc1aa4f91862a187c3874f8f87a2185a7c6c3ef095214e27c5c88b10a93e2636a86530e1d3e1e27986f30db60bfc3804f858e0e129428a4f838e0e056c18a4f818caa1c4a7bfc5370d9e0cba7bec537033312bc258802a832f065c03981989ef715541ed83950871184603980790535183e307807d0c21) (ReplayFast.packedGroup 6 0x21ae3828f9090cb1bd484948638e123e9a42dc7091bd521663848faa8e7f1c1c39f485780663ef2428c7051f01213633a90209087012c80543158e120c522dfc5ad0b7d17862d785e0837300cc0dc41bb806606ea0dbc033036d0e0601a838086ff00d41bf4383806a0e0a052c02f0149048e0218122822b00c408a40bd808202f20ecc04503b1075e02281d6870b00d41c241bd806606f20edc04503b50e6602383988737011c1cd4397808e0e5a1cec0470739178e2d785e28f33222c3cc477591161dd2405c88b101520f644588428ea322543a84815912a21323f8c89510291df644a877c8fcb216c3f2479390b61e4a3c5c85b0f151ebe42d87ae8fdf216c3f8400f90e6003a3b5c8730ed51f7e43987ee8f7f1f7c3df47a18fbe1e823c1c7df0f051dee3ef877a902320f44084781907a1e023bcc83d0ef12116432885690632194431482d90f621e23ddc87b0f75203643d880c8fd321ec42247d18fa21fa240fc7d1103d201e3e888068fe71f443f9474f90621d3a3f1c83110a11ec641887b08f2b20c43ca478d90621e3239bc8850e6d1ed644287e28e6b220c39a47b3910620b23c8c8830f211b0e43886c28ea321ac361462b90b218aa152c7b305491d3e3da82a480bf1d4402f47498e9e017a3a3c74900bd1ce63a3805e801f1ce400747378e6e003a188c70906210c66384831886271c2418943178e120c5a389c7050e253e263828f888a331c1c28c451d8e0e147228ac7070a29145e38385168a371c1c28d45c18b5a17022e1c5ad0b850d9e0278366a19701248654eab8b6a3aaa85fc481217d435e2ba8f7a8157037405550558b664152804c03920114016027900488a7013c2294ff783f23fda7f4c0991fd13f6e01c8fda9fbb00e47ee41e3809a078a1d5c04f07550eb602783ac8753013c1d443a7809e0e9a0e7c03b039d02c601b80b0815b00dc05641af8b7206ba1b6c5b706d9047601c811c823300e408c40c5809203122f7c5b50bdd3ee601c8fb8825b012c09640c38092030a05fc049017d030602480c0815f00dc05740b3806e02ca08dc0390235047e01c811e8baf16cc2eb45ed8b6a17b22f5c5b50bd5073601d81cc83a300ec0e841d38076074a1c5c03d07150e2601e8388871f00f41c7438d807a0e321c8c03d07211c3e382870e8bb316cc2ec45db8b66176a829c04d20a5215642a862a8e6b1cd400750d581a23a8a869c0bf012a025c3204a1d8a4605924d3ca1d050e0a244d34a1d955e09fc50e4c8595620a1c6424369875616dc1b486d0a19b1b4408490cca1a318f411282230da2433e25584ad0055433631e863b013a40da1b3c3670751432e04b80c0a1930fa429c83270c81431e32881b50461431602784e8a1870f6c233843ca18305340ce50bf8d020f9422f4f4fa12e009407f81e305f53a0e7418dfb05763aa26e8cdd11eaa10cc7a74d859b2234e40b68d84a103395471881751b4d222600c801b02c51c3638688888f8b42043e250bd8dba193480c50bb843e096a3cec8650f3942e61ef8f84a16f328c6438f9582da330a721ce451bda05b46a947118e0a1c426f5c2151f2935467218d5102da37aa85ac2390c811ffe43287fea16700f475d50b19aae05b472450af912642b63ee8352a15706d48554847853e0afa3dec2bf108e21943de50ab8dca16b4328827f041e1704118884510f61e6a854c7a90f95429e6cd82bb1b0942960f38cfaa14701ac03782909d5719f42f64e7b807600f473d8eab0b7a3a82850cfb70fa5427e15782f2a13b2194423474b90e61d2c02f447d88fa412e825805ea0c7017c83181b6a137211443d888ca133050403f476791061d9a436c88b10da1b0a3b0c8850ec1425e025804d05f521be43d886f0d851ee644587b88eb7220c3ad509590061d564428754a123012c02682f6a0e7038c03f507186de12e2831c0090e9141362d0819c8e9b017c3a6881aa097412c3a548199032412e4398804a04b1d743c4c8730f11404e06c807e82cf075417b416582ce007c0b247159f0a1b7c38a501185f60bcc07f814102593ef60f681b69ef71a1c3954b098a6a213e31b872a90430874015481781c6066c03d849c856f0adc15a90428937126c41047f990f6205a3e7c7df0f9d1d16432884e8e7719ec05d827f04ed100e201873b161d100e3fc8afd161215a4581857515ba42642a684031582214c3a24b0988062b0438486430c5a1cac1a28a2f042a2c2482587c496131c240a98314960f20d42c047fb9f6e221a3fcc40315821cec58787450fef221c3fac8950f8a20843d1c7090692056c21f83130c523ef23a2c7090c861c4a39fc4a70a9e145239ec70902b6154c28c473b8e5e1cb433386690e361c745818b0b15a226d423882891e8a3c14072849f00fa0a6a21fc3491f05100e319843f15fa1cec56e83df0c62100c587870520c6190c8088633087e055457e473b8c6610fc57e81550c6610fc57e87a30aee2bcc253863108062c3c38290630c86404a201c4030e5e2c0a201c43f15fa1e8c201873b0e521c9438f86410d9a0ca239dc43f15fa1cec201c70720c6190c333865b0cd22b4458589b507ba11c405184030fea1d14410904c8e771e8c392872d0c822c2c2d985b5160e2c2430785f31a6d148681b8640887f10fc58787a30ad2240c480873b0a4214b47bf8a2f032e)) (q (ReplayFast.packedGroup 6 0x48d475d8407246f3afc913c40f1d853fb60c18d9e880f101c1f292351d7601940368079075e33641d983c11d7a3b1c26a84d906c20e949108fed0c2e1b4434090bf0c8202540d68411856600aa203d2351d76130c0a18e29029237cc075814f1d3e016c02e83af080e3afc1d983c11d7a3b1c1b09005071a17a42dd85cf1d0e39fc0d082bb024606ec3c6876e880f48d475d8505029e050c03983af080e104424e86a71fde0d84802838d244e19f42f682f50356019403680790d92175c15982a7005608840e652358a0a01cc03c83af077a0ec41dc8ec71d7a3afc91a86a7093948d61d284810c2d48ce1d7923524663f4c75f5233875e0ecc1dc92331d7948d61d78ec71fde0ef4919c3a107123aea918c0830179143e7628599081e3aec1d88ebd0896367c28781432455143e6cf8ec5075e143a917c599093a01cc06c8d9f1d8a143e287922d89ba48ae0c18e28a4530ec475e83b91d7e0eec76084d90b32141a913c3af19b2127424b865d0c821a6433e83a91fdd48961d7842d19b20ecc1df83c11d7a3b04763900506c20e9c2f384d91d8a10d46cf80c5012e025432092238b8e0e32910c5cb0719487e04580d30181487636682f6a437023c06f80aca05740ac80c47f38406073a005d08900be1db43f9812300160e5a90cc5cf0721485e25484e4a42b034c05f521382ae05c2908c4a70946305a3ccc79906a5483e84d85be9d570b9c755447b828e0b24186447588ea015c23d520d83420762905cce719a2177c66e47e381ae21ea304c7e30c11482603a80730619481e36f9018a40b433c2725203842a09da6f5c3c51bd548063d48276a3ff06840db51fd848a073a8fdc0d7052147e601e803708491f1e1a682151f7e1f1c18a51f7a16237c28fac149023d47ce364832ea3e313bc08984a3097547be06d80b2a3db035406151eb8d0a47a60f085eea3cf1a1432051e5811a058a8efc0d3016546fe8ee91df237d478e0ba8d9ea37f46fc8ee47998f321f528f0c1130581477e29191d6a3bb162c39951db869602ec6cf473b86961cea8ecc2af05e92bc6603811315e1475e38f832aa3ab1b5438851d38dbe43ea195c2af069e0caa8e8c4ef0b01473e3279190a39b0a7c18951cb80e60a628e4c3dd0809471e8068772a38b2c0463781b51419470e08391c18966008c0b151bf869e0abc38f871706520cac31e82250da2041c0b151bda376301c27a8c52a37713cc2778c30a3734344194516382b6458a8dbc1d504f1425684a80a4a36b194c38951b385ea46c607f812ca35f21e40f1802102c546b61a5906ea3570d2c107916ca353072c16d486b82b60d24435443f842a10fa8b1c34922c5469e10a8f82a34b01cc08c51a38d0a0e942f551a187ae1862372c1b50dca17028cfc6df0e21467615881e290c70d3410a8862a3371bb4368519982b60c5a8cbc465084946560aa9193894a145a8c8c37d0b85463e0e582dc959f2b3c2338adaa31b0aa48688ffca31741fc80c5115832244541ef867b088146261a18eaca30f0c843685185a0ba19023a1c0bb07b609ec315c7430c5543f637690fca307097c20d85daa3031a14895517f8cc645f637685d4a2f7055428b5179811600aa8bbc6e1203145d60e585d69e9f19ec7a751738cf641428b8c5f10bd945be3708710a2db02ec33d8276a2d7075413d516980fa01e4288516782a214628b2c0bb0cf6430a8b1cfc1062545861f28578a2bf01d48aec0790329456e2f885d68a43057c0ae83270a41456603b838aa07f1c9c81f8fe4a2af05342888077033545560cb8ed6a2a7403c28c51518e8221fa8a7c073093d453615482d8a2970c7c0b2425184a219028a4c1cb228f19942ed514580e614428a1c6df21ca403c4425141866a1c8a89fc09902c144f625184b8a277087c194513985521b4289bc6df09de44d638891338e1a1602825d04b08f144c604a80c4a25f087c7fe512d811e1e1a810c3e9204144ae1d28458901f0d941c4480989e616023efc7df10091fc61be864f0dc6128c25c880f101242743f885bf099a44a62f883930bd5449e089816ea24b17c427686fca2472044448512186c20e9a88fd019223b1fec189511b82a6437288cc68307920f5c2f551178d0617bc2f581ff0c3144561c9812109cd444e36f90e4a2230dfc3e8805e90eb219437e8815902a21d2887c5f10df91b0e41486c2a1ef198487b500b86fa402a886c093017d442e83f8876a213053c28851078dae17d437f51058416185a583c4ef0e2b1c545835103905a2092880c093018943fe2fa8fab8c9e3eaa805d00b110943f60e582d6a1f7195480c50ef82aa43ba38ac82320fe1c5287cc1230ece1ce287bc6e90ba943d604980c0a1e703fc0b050f188fe0f9422c473f87ba1cfa877c51721db126c2c050eb8b7e43a625c90e790222122872c6532031437610a90dca1c71b54870c6532126437e8079018a1bb406486dc7fb0629436606c80c2a1a7038c0ca5093894e416e1ee8514a04314ec29846138412184a808c3df0a29402e25c880d10493f1636c84f50df93ef62b284a90a613eae1be85be9f4f13cc37e4f91842a0c627c0c0d701853d3e107884488b718dc22d4deb86c20eaa44ac7350e71222e27886fc910b0f747c248838d0a416a43dc04921a521e61598f4e90e7425c80847158e0a1c52438c0371f89) (ReplayFast.packedGroup 6 0x51408c515d8cca175a7f0c38d0712198c7f050b3805e033c39c50258c6618fc213469987aa127c35086990c813fb61eb86151fda176a7f7c1b307053fb630b86590c293f5637685da9d7b12dc1ae837e88c301cc056445b88b61182743c5a3032d27a6341872a8f631d243d8828e90af039424f4753882e127a2f3c10d093d166603c91ca8b1318b431b84268a1f143c27a84f313d1143e4f984ef13fd13562f98c50891f3edc3e98354888701f403a849c883303dc08c440981c2457414c43798c8e40aa1b8c0e5093a01f414c42178c8e45da109c3c10d1e09cc13c8213042e032c44a42d38d2620c43ec41d98cd21bac391410d881210643204081827203ac2648122801f0ebc0078e8f021a039475f83b307723af475d83610712003c747810d01ca3afc06b8d9f07663af491c8ec103b202042c482d281030ebc91c8ec1001e3a3c08680e51d7e0ee475d83c11d8e0ecc75e83612446037406b8d9f084e02047f941d9801e3a3c08680e51d7e0ecc75e92391d8207641d7837109b214221b8c00f1d1e04340728ebf01ae367c1d98ebd24723b04169cec505a648b491942d39d8a003c747810d01ca3afc1dc8ebb01ae367c1e08ec707663af491c8ec107ca117c2f3922d1bd504360078e8f24723b040ec83af021a3aec1de83b107723b1c75e8ebf04121aac7e8803705a60dc424e8fd50886143c214866b05290dc60868ebb07723afc91c85a51d810b4e0868ebb077a3b1c0078e8f07723afc35592391d820ebc0cfc5a5093d04360078e8f03b200f40cf8ebf07660f0475e8ec704123f42073c44b0181003e1d792391d82003c75e83b31d7e0764073400f801e356491c8ec106e2136426e8ec51c520b4c91c8ec106e213740ec800f1ab2043401b8fd103fe082c17c4371a4723b040ec83af0a190b4e0698fec821b0ebc7638fef07820ef475f8ebb082648d2007c3af001e3b1c7f783c1077a3afc75d8361244e0e2200ec50908fe0e9a007c00f1cfe00ec91c8ec103b20ebc102810d1d7648642e7801d06c248f403f410d801e39fc102803b03b20ec41dc8ebd1d7e3f4406c8d9f07623af491c8ec103b20ebc086850c83730414368410da4723b04040c4d909ba48ac7624057854e1b42029c205004a3ffc16980518b9a0742007c1d9001e37cc029822d00a20de475d83b91d7e015c042924080a7046407c8e4a80a30de475d848f045a02040078df3021a07fc74381a103b2014c028805d0eae1d4c3c4885703720ae41b8811b01d203e439a80851c950de6247822d0102003c6f9810d03fe3a1c0d081d900ae01741d78119023e009c07c82b90712392c0db83f7010a1e24924410d807207641d7807f00360462007c48f010208b40ec83af1d8605b47568e4b248a3a1c0d0800f1d7642cc1bc8d9f010609ac0868fd100fe3af400e83b3246d043691c8ec103b2015c02e83af0416043474f8ebf057648940db902501790de691c8ec103b20ebc049810d1d7e0ecc75e836124421352086c5990a21003e761848f24723b041d783b1077248a475e8ebf001e367c22586a7245d003e040848f1d86491474381a1045a015c029805100ba020c135923110ae06e4086837106f2003c924c7570149491691c8ec103b20ebc02681ff00fe005c85983b1077248a475e8ebf1d8a17a41d583a909ba112c7f68e2889271374096448f9d8e0f0475f819fa4723b040ec83af01cf16942884081a4723b040ec83af01023b1c7f783c1077a3afc75d8361091e0e22040c0e71be6020475d83b91d7e03646cf808307623af403a822d24723b040ec8057075e124c1bc80a50ea6067c0758e2909ba1432249c0811d760ee475f80d91b3e020c92280811d760ee475f83b11d7a01d491c8ec103b20ebc0d08e870bd214442498616a4630ee475f83b11d7a48e4760805700ba0ebc3c280090eb61eb4918828f085a1a247619229245d49161dc8ebf045a015c02e81b90f121d5c920c0a507ee4902073c0811d760ee475f80d901ce367a0cfc3b11d7a014c02883710e6a067c0d08e870bd2078a073c1d9023203dc07c8e2902ea392a040c0e70102020c0428d9f1c96036475f83b3248a3af2923c0f9023149161d7836124423b0c75684d5875e0d841c492391d82076466c850d0a22135429d86d1064204140b542e585ca1b42073c0e724723b040ec83af071a0e441b0923d9d7a0ecc75f848f891e1442073c075045a015c02e83af0b76039c1fb80a50eae1d643c4880703720684743923d0af6123c75f83b3244a11d475e8689248717a430b40e7875e0e241b08ebd01ce0ecc6cf80d91d7d039e04f827d016a039c920d2391d823b0c2cc854b0e3e3ab291ed2391d8207641d785108b9f173c1c652399d860eec75d83af076a3af41b083bf246f3afc2078388880f023405643a38132058a0ecc1d91d820eec75d83b51d7a0d841d7838903b23b041dd8ebb077e48da0ecc05d075e053c0a48e9f1be6101c91c923d1d7e0ecc1dc83c11d7a3aec7638deb074617a42ee8e87071a16ec2e78e7f057606840dd81d90f221e1291fc75f0f22076291ec5a5080e141a91dc767024548e620383af24663afc91c80732476169424e523b891a141a91cc0730b4a125a919c3af07660ee475e91211d75101e03983af0a0a101c91984971d7e0ecc1dc8ebd1d7648d61b08388880f))) (q (q (ReplayFast.packedGroup 6 0x3af49b1c14b1d193af60f2830c824b079468081251dde0bac77481eb03ce3c249ac8ee0824b049468081e903de07dc7748ee11d7a3c229b0c01b00260f34839535f87ee4c7e06d80ac9d7b4c7c914412583ca03dc9b082d5004a040416c86ed039e08a4013935f1e12173c77e8eef057238040928e8d03d23ba48418eff03ca3af400d801300fe186484a80d501c61a246b58db71e0210cc2285361a6be3c240f28d0105d63ba49ac81e71dc14d7e0f581f71dd20bac777535d818236da75ec05d00b203a400f807707960f541eb83d11dfe3c047818efd096e04543b187e51d7a4d6e1fb83fd015a35aa9acc103004a48a41628050a6af12dc1c48efca3370a9c8cd535586c20f141c453538aee3dea1d9c3b3072d4d46914812ca69f0bbc368534d87920e9a9a5d2151b6d4d2604580d301594d1e07b812c85c30b84368534584160c329a1c013003601fa9a0c011003201fa99fcfff02310b1616682c50da14cf603980770a214cee20d8388a223011c1ae91109fa70f542cf8fd2a673082c30a53378d0a17b27edc2c91fb54cd604780910c814cce26d932e8b9f0f442e752a183f24a821ccc35d0bbe0e62998c08307fa0292997c14323614cb60698786a12b00dc06d807e88a30ee406583fd0106425423c4447888e1144320419f87a6067a995c3b106ba0e5c1bf87b50fd94ca61a3885aa64f1b5480c41d986720762992c365071d4c8e1d780770fc23af41fb80aca48708b4052423580f201ec921422f845e187c11a53218b1a065298fc5cd05bd4c760d080450e8e1d240048795036e09fc0eb531b89be040c096531988aa0e9a98bc1e7034206ea98ac45521e900163f79089000a0e5a989c49d092e1974214531183c60084060530f806a0eec844530d859e4afa985c6eb0dd20742984c25904be037405652f5812640da975d2eb25ea0b62983c68f19bd429620c8cb699e7328c09c8ce0984717e46114ce999d2429467953058d52183a981c03b006e097a980c1490a214bfe08c82d8a5f30b6420c82f489ab16cc2da8c5309aa312a20cc13d08314bd697a814520060972961c6690d8a4b0c97c8722a5fb038497dc14503394be67438cd6a5ef42243e08306a5eb168c0a292f381b60672978c59f0ea54bbe20b80aca5db16cc2db92e899d307c40f58ce8a0c706848315247828e491a975c14b0b46067407080db04b94ba620d838e996b035c14c4ca78032018c0564bf78c6a18ec22c8bf71965329636584e30c6a18ec22c8ca319be337467092cf25d23392628cce119ca15f466f4bf78b6a32d46568ca7194a1a3c65484310bbe2fda627c07b00fa0c32623c5b30b6a311c62885fd189d4ba621884c517894b0e39792c2a5cf051408f4c27984e17cc61652e597362e5c2fa8b948fbf13143ef52e381f20472804c5b905be074403c900924394b861e692ca9a6316cc2dc8d30a5bf007c05652dd8fca1db296dc047008632ea96cc4f519c14b5e2d985b50d4e183a687cd2f0df6343a96ac71f19c54b4e18b86290a354b462d985b9040a0742875c64f06fa43aa967ccdb096e3382966c54f094e145a965c5b30b6e0e32961c71f25854b2620783cd07154b1e0ff82f2a58b054c5ae52c3832e338a848c6cd21214ad601c92b4a58301ac036819ca57f051c08f52bd8b6616dc1e7838c8ea7037c3a952bb8406096a95cc0df092d34c610181d09983348c69884c919814ade0fd81e2a56b03e40469036a5670f7c28c52b182a64732957c6e90e454ab68508356a2eb1bb48ba50838796420a3a6c74d09fd1f7e1df857d08620e5c3ef8476a5570ed41ae84b7073614043f7881aa55319942ea52a7828613741e4850ca10707fc841497b8df616f44bd52a586c20e32951c3ef08bd4a860d381cca53f03743c3529d856a088c194529b8bb608142ea52998cc60e1c2ed52978cd6097a917c6d7245d4a5606e80e508494a4e06a910ca10b18fc11190850a614a462838ed6a51f0fa429d8534a08b1b3c822528d8c7e088c1128198a51719fc82f528982960c32943c4f50e2921962d78864a50b04fc09652838d9e147c2958f7d06614a0680c900f202149fe38f8ed4a4fb1a243858732a4f743ec8149038a4f3406488586fca4ef0d3c19852758a0e3a52939c46d0c8e49c64299018a4df15cc395526da06e3e9243ac6730b5e17e443a526b911e20c43485269832e3b4a822c53907ea41127c6c5730d0e3e34192872aa4cf12a42715265874a138a931c5fd0df949861a789e89fc716d47f1525f8aca400292ec1e305e5496e2f98671207149662b290208f5b1d543d65257a45a1bf240ac6fd102a178292ac2ad1ffe0b72929c5530b0112d63dd882d10de0b0425a8700a4a320b4430524f851208c2423c2ff108d493608384b2a073192c81c524b8df612e2924d09d104d49161e88390a483403c28b523da1420d4a91cc28906a548de1088310a11711fc845523585523ec416b8147023148ce3238712907b20f442f52318bfa170491686fea45f17f42df522d907a21da915c26104ba06fc110802aa3cf04847fd51758cca45d200ec01d0711049e012801f024e48127f9c3ab074e3fcc8f3522982060404368521581164852913c0d50325124e0a18492a44b12dc0758114885718b431b8424884710ac3188422a447107c2068640a4330ad4111832ea397) (ReplayFast.packedGroup 6 0x45415c82bb25123bba040ce0100ba0ecc2e78e39010235ac782813100863b84018805301d205340a58f031dde0b5415d81150ec61e2c05081b7037a47fc00685bb1dd209848418efe84c30ed43b440a180a602840519089261e0efc77e8f01081e168456684fd15a1095e12b863304c102060988ee100a603a400f801b212a036c3c3814d029621c41148f031dde0aec08a875f0ec61d9c3c591ff1dd23fc42f480811dfd173e00d80ff1cba05b47468d6b027e42521d9c077075e0f2c1ea83d707a23bfc7808f031dfa04e402c81251c7101661eb8f0307a23bf41e58eff06ba0f5478083af00ee007c26480590fd60ecc162c42d08664d72092c03100a6007c07f8e5d02da35ac90a80ad1b6e0fdc3b0405d9c0200c4029801f0036017471c80ff1cba0494746813f058a173c0b68d6b1e0a425406d9215015a105c9b483cb1b6e0fdc7808efd1dfe1d8606591108b9f04fc01385cf1dfa12dc7818f0507ae0e6e2ce8510858b340409b93591ddd076e6db93751e0d049602e8e39004e0ebc1628eff024a3bf41dd83b91e063c040a184dd26860e9c244850880bb017477f83cb024a3bf40ed83bb07723c0c7808e8d06ff0534071934283b7017477f81251dfa0f2c7008131008600c4029801b004a076c1cd8073018e1d2c3ab837f1d1a425407180d51ad63c046db9331045207340e782ad1ff10e6e00987ef1fa1076e02e8eff024a3bf41e58e01004a3c0c0ed85bb073607343b085c90b7612dc1e58131008600c402980e9003e009c6808791070a1f843da87670e8e1f4411f80ad1fe6130c09147d19ad6033c0648f0101ce36da3c8c01f07ee02b46b583fd1e0a3f4c7804761896e04c4021803100a6006c063805f0fa20e147468073212a038c6b583fd1e010e6e0ed85cd1c02017477f81251dfa04c4021803100a6004c15c82ad244a0b643b187612111076e02e8eff024a3bf41e58e010262010c090803100a603a401281d105720ab4912875f0ec61d9c3c89089018e3af47fa82d90bba17a43638ee90212048c0ed84c7016e0e6c7834ebd80261d8606393631fa10e0e2648131008600c4029801f004a0d7425b8769244a0ae40e885bb07061f843da87eb0ec21d1a3b4c4c90086014c00f875f0ec61fac8448761872e031c21680b926b9017602e82c58762049477e405d9c0204c4018805d1e061da416283d70086014c074801b00261d823b4c3d70086014c074801b0026130c3b0c1230eda422406387ef00fd0dfe1eb804300a603a40a7934326ce031c26190f8858b132c283858f1e0d049601385ce80bb0094013936f01021da43b08131060248942dd82b903a10166098804300a6007c1ea83d11e023bf485993231ad5014e01281e500ba049471c82c51dde07bc0fb8ee11e1201641e583d707a23bfc7818efd00a638041bf82b903a216ec1804053858a3bbc0fb8f0903de3b84680805280b30b1477781f71e1207bc7708d0100a60b1477781e91dd20794012805903c5174e0ba8db6860312dc1ae808125ba0e0a02cc027058a3bbc0f78ee103ee3c242e78efd1c0207a477481251c7201642ee85e91dfe174c781837f09920c0495545d39fde3af41628eef03ee3c240f78ee1004a0794028801f0036004c68090cf0ba54c560a690949fdf009c1628eef03de3b840fb8f090b9e3bf470081e91dd2049471c82b9055a0b647fa86c70dd617a40848eff06fe3c0c75e84eb1e0a166c1674ebd8a1a1fbe0a68e8c8ba70acc368437f86ba017402c837f244a12dc2dd87630fca0e0a1bfc4c900ba016491284b70ebe1d8c3b287eb0fca207c1bf84fe87374c546db42cf8a461512162c01f0036004c01280271a020b1477081e703e23ba478482cf0bd23af4867908323360e6c0a79344873734041628ee103ce3ba4159801f004a004c00d802703e23c2416785e91d7a433c36890830b963bf437485bb01d2049471c80590986174c09142cf9dfe0b1477081f11e120acc0928e3900ba01640f280e9003e006c0098025004e3404167814f07ae4d9c26190cf02461b443b692210fde3bf41ae839b0bba18548cd9344859f3bfc1678f0286ff01740f2835d072e0e6c1bf85dd08ce18541ea8f00859f03a40928e3900b2132409187690f6a1d841628ee103ce3ba41738efb03e23c2415982cf26d63bf41ae936d00ba016491284b71fdd4dae0928e39004e34041e8838d0b964dac36842cf858a3b840f88f09024a38e402c80271a020ae492a86ed059e38049128efd26e30f441c6536f8b9e3bf29b6d2bf1c013af61e583aa8ba74dc478142c59a020acc75e936d0da200940f282c503a2174c77e85bb1e1207ac77482e71df6049471c805d00b203a400f90171e064dbc77f93730246131c0c08f071d1a36dc06a937588aa03029b9c02503ca07442e98efd0b764c2c9b8cf050ee2207c3b487b5024a38e402e8059261a380408484b7070a0fdc2a4854b0a4615ec78384c709fd4dbe1ae84c902461da43da8383096e4c34700536d9e1207ac77482e71df6049471c936b820e05dc72e52a9839a4aa40e8536982da35ac06d9365883602b275ed3651d794d9e0a79366a6cb34040298e01004e0ae4162830b095a041c2e78e5d1dfa4d94781936787ae14329b2c1251c7201640748027244a1d7c3b381230102131c77f81751e0e0f2c98c8db69d7b)) (q (ReplayFast.packedGroup 6 0x9c13082cc80b3016c71c812b0be2021c77f805500fa009c1cd80591e06016c71c80f71c0201540fe81f91dde3b8416a86fb05762bca02cc08701423bfa00ec05b1c720404081805500f201f401380591e02049478483c3077a3c0c77e84dd00390496013805b1c72040c08080591e020e0c07b8e0101fe397402a807500a603a400f81ff040a082c7748ee11dde0aec0508f03037604543b1878b23fe08a40b683bb1ad63bf420980ae8143016c9538e38810f016c71c805500fa009c680808707620edc77e8f09244248a2043c38300b638e407b8e0101fe397402a8075003e021c77481f902da3a347828d6b26d2028477e8f01024a12dc1bf8f02810f021c6db805b1c7203dc70080ff1cba05b490a8d6a810f015403a801f010e0b1421b8f011e0e3a3402a859522bd021e02d8e39008e0e0c07b8e010062014c043800d072e1fac39c80cb1d1a04cc7804087808e0e0c02d8e3901ee380401880ff1cba015403a8053003e021c1ce83970bbe0d747848efd040a082c7708eef09b61d243c685010599136e02a8075003e032c06484da810f016c71c80ff1cba021c023838301ee3804018805500ea014c074801f0fda1fac39b873906ba032c0648efd09b73c043b48d6a8707016c71c80f71c0203fc72e805500f201d403e801f02723c0c28684db1e0e02fc0be8db680b7016c02a807d098601e41c183af8a1a3c0a1cdc3a7266e0eaa0dcc10703710e0e02d84c703b73c1c02a807900ea0e6c746405b80b63a34099c5a9026506ee02a807d004e12dc9ab83831df904ce8af805480b73c040dd81351e06015403e8079026238040998eef0a1a3a3407c8e5d01fa048403a801f00b6001c2c884ea837706ec70080f91cba076c02a8075003e05d49ae41db89fa009c0dd8e0101f603f402c81da847f08fc32041db885a03e472e804300aa01d402980e9003e016c77f8005070906ee018804300aa014c01383af0f1613f40ed90891dfa0f0478481ff040a082c7748ee11dde068415d81bb0b764dc2280c2bb23fe08a43c343af8eda03a4091439ba6423c121c2c76d02450c0608680ac83b700d41dc908880ab01547464059875e0f047848d0107720e6a02ac055028a01649a180f91cba03dc71c80d50ba5016603b8055028a067402c85a71e05016603b805501ee38e407c8e5d003e016477f805b82f205d40ed405980aa016c78083011dfa03dc71c84c9026a0ebc03b804300a6007c02c90b30ecd0c0607b8e3909920ebc03b801f06ba0c043f582c5072d0c0601a80f71c7204d402180530d41016e02a814501c64134782405980aa03dc71c80e92475015600f8e01060203fc72e8e8d00b63c0c02a84b71dfa4da478240559d1a140418080ff1cba0164784805b1e060f0c02a8e010062014c074801f004a173c0b680771ad63c1498f921526ca0fdc6db8efd008242243a387630f6a0e1408a4501860238042e7807b018e064c74644d9878e112c1d3444989c211241e38f01019e032c6b58db708aa487a1c1c40f1e090c0671c804300b23c2402d8f0307860154700803100a603a426c8eff09923a341808efd0a02031c87c430180b63c0c02c8f09078638041c18ee10b7a0c02280c0591e12016c78183c300aa380402980270ec23c049b083cd02963bbc37d8f050b42103c9ab849f0716140434485bb0c1220723b4c41301591d8600f87610ecf35ac9b28f048ec30164784805b1e06010c1e1805500a603a491d90b289b338e400f84d900ee0f1c1e28f011dfa4d6c27e805b1e06380425b804300b23c241e180550062014c01290890e8e1d8c3da9225070b0e1415c85bb0b7a0744770459d8af6065227ec0cf0b39136602d801f0036004c01284d91d1a1d8490244d99c72136427e8f071d1a1d86782875f8b1a065a27ec05b1e06015407484c70245136601383a700860164784805b1e060f0c02a8e010062014c00f801b00261db43b89089103e031c03f84491e0e131c26c8f01089636dc0648d6b015a105c78244d9878615f4746850302961bec7774449874e112498c8f01019636da02dc05b1d19107e06f92ee80b7016c7838591032d016e26c8eff083e38e402180591e12016c78083c1029a0154700803100a6132c21884fd079e3bf41ae83970fd61a8639c90b30b3b032c9a58d6a89fb006c009807f01aa060c6db44d9883e38e40a6801b00260f2403f80d51b6e13640c18f0689b30f240a684d90b22142220fc37f1c010e661fb838886ff03fc72e82cd029a036c782859d0329015670081311c7203fc72e8055059b05b46b5405b87a60dfa02ace01026238e408081371dde04e47818e8d00aa016c09780591e12007c00d802501b642541e483cf07a63bfc77e8f0106ba0b149af83990fda1fac3da8801070211dc2dd85bd0af63b8478281d1039e4c7c20f82cd047e4baa1ccc39905d63ba21d9c6a10c31098625b8efd1e0a0f4499d405d8f860c1a02cce0100ba3a341308d6b02da397478280ff020e041471c805907663c0c2ce814d0a210ece02c80271a0212dc1cdcefd071a172c3684261803e006c06d80ad04c23c0c25b8efd08363c12130c3d72629028606f8417243621c2040c4b726ae106c77e405d9d1a38041d985cf1c7201747708f0501024d0c050839b1e0502860718f01018e04c4021803100a603a41df90890ec6) (q (ReplayFast.packedGroup 6 0xd2c555529786962aba944c2af0dda48fc0e482c7235e0bca939c34b156147060dc91c0a4b34154921c5d71f1e176a881c4a514620bfc881523f8bae176c1e88f8f220a4b1a56fcadf17ce29ac60086e7094a0a1c17f85f90de21bfc43e88771062208c349861d0a35440e28d91030dfd48ee92886fca46f01e40fe811905b548be06b829a824b1b640925225822620ac910c77b02dd486e946904506613e8e0e18fa2a3ff157c28b51fd8cba1a041f290bf08b235ac4a38424a33740143f95183811a02c242ed03920a221721c2c53f070945f62fe8645213a1e744188ebd04660ff434b47f3855245f407c8fb10fe60b628bec2a9246a073c03c820325fd459e0a0812c8c5719ec13f820f0c5545962fe83aea2a70fa432e8520a293193436e85c0a0930fa429a42ad8d9e0ab48248538875f19d41d7513d83c206ba890c4af07e614c2888c3e9204d441e1ee91532179431e36586408c570f7c315916ca167401490c50af84161862842c27f041e431a839c21f1f3141a633c85f3075d413632f83ef20d1402e2549258a00b008401281629ff3008410e93089fef083c140870f218e1e844494ff5a2ee1fec42d4c23853e48da3a1c5fd1845179e33d8742878b037c2f34003876a000a029c3c500a521d61129084800b011c00246f58dea21d21b4c04f06d1206e376881a9fe71b7c89e44498c8e11221d7c647075d049e03681269fdb082c7f64ff18ab249ca583c54f160d3fbe371900a89bb012c26e4fd3819a490a780c5b323353bfe2cb819683770fcc0dd4efd81ae4c42774c6f1220d1d9e2ac916487d703743b34051840a0142050c3eb014104f609e93469dc3079c8ff4ebd8c8a48ba432c67710c938e61e892209b6f08048fe4d6b81164cb24a3c3c5254921c63769148908f0f14890481d878a40123f6c03b1fed164614387ea88130a1c8578216862f0d3c7cc42b7855a1642122c643056e3074322864b0c92191c60c89ed1726308437487ed062e2cec10f8337183e206c57282ff2306071c122825d0b320c342048e9c848b0adc60e86451832192c4f686430c922e4c3238c210dd21fb418b8b3b043e0cdc8c181c7183e206c57282ff0b66091420d92230baa1a0c30b8a71189e0a1c777481b8396452420d92968d1b1f34414851a862f0adc60e8645183219245c9864718421fb429e8c0d02ae1ba42d9861d0c3e0c5c18a87c90f9a3edc41688290fa6146c25086b30d721a3402b8ae48d1b0adc60e8c1f05fe0d4c34686fe8fdf1b6c42347ed856e30743228c190c9627b43238c21059a0cdc59d8349056e30743238c210c9627b40ec8ae50c8a306460f82ff059a0cdc59d829f0c3e0c447db87d306a60a1c53847eb868e48f4994478b83aa0bca30dc7cf11261c4218bc34714e10ade3c58643128e251433f82b71676186c572829f0e5a3084326865318322e4c2d987eb062e05440ab8c0d07d21904110821d03310c5e15b8b3b0c362b9414f872d0c3e0c5c3e7889322de30823f5cc210c3e15340a983170fd63f0460647eb8a9a15d45e487c714e1186e3b8878b0c9a30643769175039617c43058c1b183e1b5438886f10c36223c4468745105a178c37f81d505fa0a9c3f0c2db08320bda15bc78b0cfe087c3968c210c9a194c60c8b930f560adc3f083330396452420592968fc31cb433f878b18422b9437082b70c9a30643d5865317260fa460685b30c3a1c44443900d20be3e942a684a10a290ade3268c190f56194c5c983e9181a25144a382b7043e18743768ae522de221c806905f069e15348b383308fa3221c38847c3a6aa17aa3c8d07f0e211e2e4f686550ee31cb4610444184f618a4220476987ae14423b3c201048a0a6a005c14700151ce61df80d10e711d9606f80b2870b199c391400ba61a4cfa001c0470992002c002800307091d8603e873780ee0a62350c043026a1d2a304c1cd22fa073a2eec6810531113e06c844f21e9174e32f86ae8b9f037409945bb81ae44322d0c09b013219022c8c2ab005511d640384748a6f1a041f285018cba190227ec19902ba00aa26ec13f20e5136e17f90bd2216441a268c3db0801112e27a87010d7212e2224c28921f60ede8148694875f0a1c349439d878e0ea21cdc14503250e5e33a827687071a1c3418a6486ff13340bc84d086bb16bc3389050859b19849574087810e10820efc13f03be04b42588530858b07040d7426181aa43d20efc13f263646c429b41db895215cc29841bb8046009c25781610a6d068606d8133811a1e1a092c6f509e221d2050c0a704420272043c66b0f0e108a040c1b51dc1016e98d86d080b313840964055a112206c2814053a2420d847f0401d80aa01f403c801d09860ebc02d8e3901ee380407f8e5d00aa01f401380531e0a02041664053803a014c77f84c503b5014e00e802700a6015403e84c30756077c02a807d004e0074261839a80a7009c02d8e3900aa01f400e84c3075617741c180f71c02014c07481ff040a082c7748ee11dde068415d923f022900761c1805b1c7203dc700803100aa01f402980e9004e021c77f801d00b23c240ff8205041602847748ee11dde3c0c02282bb024a04543b187652112207c22484ff1e0e15ec2be8f011e0a1a9c97884431ad6112c0648db6824b016478480871dfe0284781805b1c7203dc70080ff1cba) (ReplayFast.packedGroup 6 0x1cc41698b7d190a3e0a169c2290e5e4eac39882d316f61c2410a8153062a1f2c3e487cd1f6e427440688290ef21e043e9939b06aa0a141418305054e170c5e0898b18d612949c3816f0a36145c0b88bff021e0f641f1854d0aba0294343937f0eae02d43b5812303110b4e39793ab23520b4a900c02300520fcc0cc51a982a64f027c1c21519ff054c9df42d38cea0a1c3978c7d16be262c59193b10c9245d42f882d3273531f694b81550b463912346c4a502b60f743468f8290bb192c67f8f031f16217437d87d506a5315622f83d910892aae783835702fa48043ec498b8ad24a3a424c7292701179e7ea93b30bad04963ba872f27561cc40a885e7024a2df45588c850f674e6c10a87d51f2e0c522f3c7310e5e269c19f932c824b1dd40b2856902a21cbc9d58731024a2dec5578709042a0c543e587c90f9a3edc84e880d0ef21f4c9cd8355050a0a0c18282a70b862f0480593b718aa1a1c5ff85610f8d170e17e82b902de042c2e18c7d0dda46a22e1c98b0db216b4327837d0b7e170c2f886fb0bea180c98e84b91902179c25186830bd62ffc1d28c54824b1dd49e181650a26054439793ab0af64ebc9e2812514b619243d983570fb21f544188f97062a188c34985f10bfa45d455247b3851a0a2c39c412582ca15a480593b715121a0c343812515551ce647288e914b61ce49da8aa48e73192436c85fd06fa16fc42088490fd23edc3be87791022218418a831302de188c10d86c102221a4425c873908d213c43ad87b3017a158c0c753c5a75e054439793ab27814f0e011802702c14f0610a8287277f0c549decfb70fa64e6a9d7c1650ad21cc43978a47275e19d49758727276e4eee9d893b990e245d4780836527654ede0b2866b0a760fa481090c7020e08840b053b1a7622c8a9dac87122ea4ece1e88388a76320f45b853af96f60a1c52353ad87ca109a9d3c675207105ae013816aa74b4eac9d293a726d64d5c4158b7b155e1f3c8d353ab86920d2c523518f8dda463a9d4c675050e20f61be883ca74f296c1438bc0a74b31f41438aa49fb319747ec53a39e4a168c74e51c781464dac8e38170a7430f6428d539fa6aa176281dd2091fad05ce1618173036240ea9cec77902dd1dd63988774a7370d2c1ab53998146195c119429180f201cc14853978176157c0c75395a03e4daa9c9c34b2723392c6f9816d1ab14bae1a592eaa71f3a6472281791c494df632b88449c17081c14847758eea0d3c7054da19b42060c71551b39b3a389c0c18eb69cc71b9c0898e629c174df49c491b3043e1cbc58682af06624b8c089938f1c160bfc642538fa4123f5c6f94b0d961a0a1c518538d9b4e38c40c18ed8a3670d3c8d9538b843e0aa4199832ea3674df49c4821f055e0cc48d989e91ef64bac2cc8761211a0bd417980ff03f60a640f180e100520ea4761859b235e04b429384e2a367162c2b688731e1a16640fd830d23654e26199912ea70f12948ff507d8ce641f29c2c1d510994e0e2fc8692a703165c747537d8e5e269c1a7937ca6ff11fc22f537d85264baa822d28d208a0cba9bdc2ff1ddd4de61a7937786624dd631c905ea6e7381c730816d1ae11076205841d0c814926371837d24924dae252936a9b7f0d4c6df82c0a6df1664988536d9fae37c2918c64524614dae1ee851aa6d34cd40564f239c123c8c25b8f20a6c7402c0b15361a612023412f535f86fa3b229aec209053120f632285fd1d7a20f43495249a492170a9adc0dd0165466e8cd832ea6b30d8c1c753578dc619142fe84a506fa0f742df92490a354d2e1448f04a68f19d4349534390ee1ee4160533b822637c27d1c6630baa3e8c2eb5337838600aa998c38709654cb674685a31e09410601190408fc3192c107884d046207540d887e0a5d73a3c2d18f0c900f055472a405f80be201c23b52c780ee4a9603d8192a52f055473051c18de613c43805103846217c40d885d69cc70b041aa8dbf8f721f526bace0d1cc605b46ba47758eea1cbc8814adf83fa078a3bac7750e5e36fc199821f0dde0d149399297055e0cc40a891c113d21cac7bd92a50cde18d456f8fa509520d2c9638125824a29aa8e0c1510ade15b42b491c1254a19c456f51c18b6a47047e44f1d8b3242326dfc2af068a269c1499273252e4bac4f4872b1ef6183c95286390bf20cc478e9101030e36fa975d2eb24e54c8e06f8132a63f13c476a5315828604b2988c0e103254c3e75283511d29431e8638530a61b06e40b152ff9e6a383425b8f2e8eeb1cbc3ba52f188323fea1b5c36b09654bbe01180c0a5bb0ad48028330a5570e2494dd29b0c2e175282ad05503c51dd63ba9103868a41cc1a291031f333e6431c872aa207165c2c7856d134e0a4c96e92728eeb4aac199821f068a0abc198815124e64a5c36c92ef13d24a9437885f9069628c408982ff0dfe21dc3ba816e95bf49cc2fc86f10db22b7c1a58a9507be440a977c6d9043e0d14157833102a21534392856d0ad21eac96383d9013613c4379921102c603fc17a82fd0e0221dc411851d06962a52955c345055e425c955856913d21cac1a1862d0c7218dc3768f01066248fc257815f0076070c27e52aba4e60a4c4d392ab25d7165c2c7856d25bb4b1c2788e94a58f0d2c54452af8c9608ca955c2af068a27a4395862d0c720cc49448342a54b))))) (q (q (q (ReplayFast.packedGroup 6 0x6f69e381bc87d70a1c1a940f58e0a16bc33885f90de2178c9ef83af0ea2069417f830301ea075c3c982a4837b26e4335822907ee049436f86472032221c806888d101a223c41884a50a36145c1ec862107c20f7c2a693e705fe0c0c3ef93e122ca0ebc14386070df61a5425c846506de0e0421084250fce166c2d1878d037a3a541f58e808fbf191c80c888d105a223c41887450bf21bc42f083790d221bf414687dea7cf153436f86472032224c3ee888d105a4f7c9f093e5850e4f8e1a58358a7c30e0c82f53df8bf21bc437f53dd932629049e59238a7b7198c2ec53d98a9a15bc2b690b9164d2c6e58d8a351472468c5204b1b8706409c3d585b5153d26e60928b1b02aa26e29eac885269715344e7c15126f126e6289870b0a921b7c3239019110e40344478831094a4dac28d85170c420f7c2a6870b139e26e419f829326952c6e0aa8b1aa78f054410f82af24ed2c6e289870b0a921b7c3239019110e40344478831094a4dac28d851707be153458d93c7069e0cf40b28e64a78f27a44758a4927aa2e1a58dc6df0c8e4064443900d26d6223c41893c706662c6a9ebc34b08114de61579378a7ab17e41d749cf869e27a447589cf170e17e481c53d3868a0d5a9e8d3cb14614f3e1a78f98a79b15b44f453cb868a27a29e4c3450e552c6e36f86472032223c84e93c902a24e2c58d8a33169748fc9dc8a3e963705449c586df0c8e4064443900d111e20c48b283af050e19d42f885f90d2a45d45b58b1b110a11a459691a30aba2d2a9e4c6df0c8e4064443900d111e20c49b593c5278f28cc8b283af0dea2c6a9e2c21f062d4efe0a993bea7830a1c67f525f82ae0d1c92f53bf86924732912c157244a45c27ffcfff02394ef61f785670a694eee1449380a74f17c49d353b188d213429d7c1b902c11a2e1be86e30b5a0f74324909d206221147d5868b08014eae44093a58fba0d5292fd25f0faa0d5a9cac347042a0c52119c651213a1e749ca823306de027c21153a3896e3b529cac6510b7d478617f91e0a703028c149923da47a35c29bfc347042a1a329b6c5af0cee2112996c4a90da1397e1a4815306ae1f643ea88311f2e0c5430f8e5e99ff08541a38cfe91171b64445523ba47640e298ec611023d4b4e3eb835aa52f0d241a9525f90463e5c910c51b0c520c528e0c6d923810dde32285ad0e1242744228ebd0432086c1bd837711291ede91087b6a3c30a7c8f0523f86fa3af291ed1ef1d2d48c678b85a71d2d3ea67d488688f4317f43d048418c8a170491888410d7648868068fb725a546a616d91a902164884409520185fa0b64085816ea3533f5416d836f021612fa8d3c61900f64cfa8b8c15726d5222e379888a9f1f1aec1604f8382ca3982731c07b109701e430c47a18c96170442587e90f4221841188e5f8c461a4a5e0c79d046508be72f822f0f2e0b442f38023004e02c408c86111ae11e5e703935b1a9108be051828902160b6c0d8822f17821e5a72fc2c70bce3f541b28f008f7b192c0da85fd2462170435d87bc9997482495f8fd71bf1321636c837d1d7a439c25f4c7d88d21a425e0d00d02aa4daa5a9cf25257e383a586d23d18452b0e42c828925592abe0b684be946319d43d48831109a28c481c4aab8f5220c41398693146307548b849cda54e116a437c2a70dda072c91f4775842a0a1c91e83108deb17c48ba46b7894a19d410a87090c924dac4e686b70d7e1bd239bc6830bd904963ba81250e621cbc39b8b7d02a62c3c1a491cd1f6e1f4c5588c8527351ece1a4829f1cc51cde39b82ff0e5e0cf408993a324124afc9b647378e5e1cc45618153069228c458687b28deb1c24412882b10de1f3c3138318896b1b6425a41258e6204941498775024a1bd413e872f27561cdc7c18ab08e6f2aac398872f27561bd413e87371f062aba39bc1530e6216649888e4b0e5e1cc42cc931116a619ac15387290e4e1cdc2d986ed10e245d40e58f010fc64cfc01e82091f1e0b7416d80a110920a6411c82e700c606bc2f790cf108d1cde13e87b3154a17f472c82090e6e18625afd3bd234d2d4e9dc93c114b62a942fe837d1cb249147264aaba7860544398872f27561bd413e82a716a62aac3d98aae96a705942b4900b20424edc08386830e4e05844398021256d2aae9da93c114b62a941be8ebd06ae1f7442549cd87ba4e52475c56f1ef523a676e8dab030638d212fc6310c7e097a37ac72f0e622dec5be827d27561664523867526224eec33586f513162d7c0aa88071986392c2c587270fc6395c2af8b3510930f949bf46f58db205942b4900b276e2d4c341868709e22ddc37a8b348e730d949da45c385120d5a169c03b006e095a092c7310e5e1dd409282d3134e0cfc2e18739148d170e397833f0e62269c2e1873982a639722e1c72f067e1cc44d393ab139a2dec10786751cba212455542d38eea049439782d3148e2ac40a985c318fa391454a85a70b46397c92f84f11511170e3978775148e054c47388eb15621cc455793ab0af60a3414585c30a2615a44c592010e71170e398872f155e0a2c1468a4702a623944748ab1275615ec54a85c307ee31ac2c5859b0b46167c7298e5717823942635c57b1cd6201c39485a70b5239dc7398e6f1783157c27c84fb00bd170e2a493a519961bb443893b506ca015a169c72f2756) (ReplayFast.packedGroup 6 0x244c987b5051203ba004c5691062191c143867522ca0ebc34a86070bf200244f488eb163a11a459740099062191c14386750d2a11941d785f10f521e741a28727001228c40d280b501764a8c4dd4009850e191c58e89c71222243c004474fa54602d40d244738c8e09d417f82a5240e223c418876b0707270441886f916b228ec34193d0854b191c1c18569054a0f864479326854b42741528a3316962882152c8310f52191c143867522ca0ebc34a85f10bf211941528683034a02d495180bb156645d459643838c8e1b7c58b8ab920324ee44478b57213a48fa13ac6470dbe0f84993888f111a40c43a28831105a1d3c2b48473069e27a43da827520be268481783828f6b19c42fc86f10bc240e437e888b072613b4933899888e71d3c2b4883105fa0d3c15782f520be4de431b84731f7a4cbc0ef875a88e7166c2d1875a801311cc107884d0e8e08c400493168e9f20c4323874f0ed71ca42cb858f0ade1d6c4cd8a4f14c20a2483e475b85fa0a1c1d782930df61d469878f0a8e9f20c432386f90a2a20c414386750d2a0d3c4f48bad08d223ac5f146f98ce217e41d7903913350f8617f8647264e223c44688930e8a20c441687dd07c215a4204834f271227a4310ca2b0b630a1c9cd44098dbe19c42fc86f10bc20ebc37e888b072613b41a7938924ce28921f0c647264e223c41882ff05160d3c9c483591596162c2cb856f15ae0e0483e4359a71227a457c428b8bf20ebc51380ed869e4e2201fc00d024a1b7c076828b007e0d642b4900b09f6223441691c127be26fc5a693cb09f10d6636f89c121f613e44468345105a47049ef8b47279a2d6201fc28b0dbe00fc2b4900b251e13ec446882d23824f7c5a68683276d00fe32383590ada2d1c01f91c086b31b7c51d84fb111e2234418882d22ca0ebc9ef8b570be22d648ba89e915720d14204428b87c215a42b6864706b213ec446882d23820a2a1f0c6470dbe16c41f0834513d24c9c4468893105a1f748e093df0c42402c4fd862585120d6a310c34513d218821acc6df06b116c632386df0b620d144f4862520164064446882d23824f7c1a58a828c4b0d144f486df09f6223441693df0c430d2c54745b1843e19ac32386df0b6214ec1f4900b218e1a0c80c888d112620b43ee91c127be0fac54145b18dbe13ec4468893105a1f749ef83eb0a2b498454744fb8c8e4c9a27cd0fb20d648e2109c21f0cd60fa481090c70d9e1c9c19440ed801a049410980ed0b16163c2c9856f0ada15a45a38b17165213c42348f7281db1b7c07693df07c20d144f4834b14810f8636f864706b306f480c42138c8e084c394858b0b2615bc2b68569007e47045cf8bd308d23d4c145c34b14f9084e32386df04264c9c4468893105a1f749ef835505160d2c13a428b868a27a41a5905f134219bc1c18469089109d61a789e914a9084e36f8647264e223441693df11221de4109834513d24e241a593791456054489342138c8e4c9c0ded3a5112503d633285d881db191c01fc87720fe4c9a006c1250c8e1b7c2bd84a52032223c44688870f3a20c4406900d13720fdc145803f037a084c1818305001a03d42a6856f2172145448380ed137503d618283030dbe12943239019111a203414588930fba221c806882d111e20c43a2879d1176264c14480ed0a3603d4077ca4127a627a2076c2890c5218841ef92af089240e4067860700bd0036182830305fe1b7c252864720322234406828b07ee221c806888f10621ea43829165075e0a1c33a80ef0be2181c2fc86fb0dee1a547c2851b097212ec2a6836f01da00345b5917f1579084e0de803f024a1b7c323901911261f74443900d111a20b48e093df27b209d49ee41bd93720fdc09286df0c8e4064443900d094a15ec0de821306b2273c2a687290b16165c2c785150c420e041bc86fb1da90e061a88ec286b31b7c3239019110e4034252851b0a2e18841f083df0a9a1f7c9f042138dbe1294323901907ee221c80680ef1f0a4d2c28d40ef8cea1294314862507c20f7c07741bd824a1b7c3239019110e4034446882d094a47049ef8275037a05449bc854d0ade15b485c8a5e837b146c28b83df0a9a4f8201fc9b9037a00fa006c5f10d0617b40ea867513d206941a280410196084c3a485b1001a1d3c3a842a596d645d455e403f824a15ec0aa803e851700c401a84be84eb1e3409241a58d0627a42f68345236d03ce0bf8358807f0fdc36f86472032221c806888d101a223c41884a50a36145c1ec862107c20f7c2a687df05160c0c18280f30de61bdc37c83790d2212e41468465077211dc01f880481e712941fb86df0c8e4064443900d0a3618a4310862507c20f7c07783050a2e1f7c1f183d90efa2234416888f10621c143a881a511160de434886fd051a0d4427c8477100a20043b5875b017a06240798122834b15743f340ef85fe1b7c3239019111a203444788310f52221c3829165075e0a1c30386fb0dee1a5425c84bb0ea20e0407787b50fca0a9440181a508ee032c13a428b8dbe0fdc3ef854d0c8e4064446882d101a223c41891c10f1a0e0c3f383790d221c0c145828d08ca13e427d8477100a00fc25f80310e96241c488912b121500fe335836f006a10943a580a7007e241c488888312151f9e2f885fd16351e3636f864720320a1c44987dd27c5)) (q (ReplayFast.packedGroup 6 0x1a4444586fd06060c14022828d08ca0004217843108660d740c781910432056409181d70f261db2000c3b50726000c0028001105e158c0c880b5017a116c3ae88c10e9503be1438356807f19c49c14009824a1b7c004803f16f20d3c0778a1b21f6224c3ee8aad04fe4e6a087d387269642e2077c2af043e4e241988b0b02a203bc8b7403f8012049436f87050e1600fc08789c90caa43ec447888711261e7480687dd067e077c4758b31050a2d6c521829304fe083c78293990a762c7a142c3df217215344f48a4316e616bc7a741df868a3ecc521410f8dbe1c140ef85690e22223c4468745101a1eec416810f0e5627a4316866f16e616bc3788285157e0bfc08984db096a1bfc1618b6d0d8217c40d884bf07c70dbc2ec428596e61bc443782a716da3ba42fa82fd0f16178a087c1df0ad2290c36f871111261f74446880d111e42744898917068a1c9c1458b1f06aa4e6c17f8303060a0a1455f93b916da0df47d585f50c0617c437d8b7321123fcc26084b90bda17ac3b68b4f021e12841789355024613942d38e2a83bf08a436f8b5b0e22221c80681df11d6189459841df8dbe2d6c38888930fba22443bc8887201a129448989170af60d14521816527360a0c0aa8625050a146c9b5817116620f8c58f80a518d611fc3ac85a308ea394201fc009024a00fc1a786f90ad21c2c7cc83430df215a41a7919f11261f7482f866f11d60a4c4488779110e1df4446882d111e1d144f482a926ee05443a882fd05ea0bcc09081d503be0d440b8834b13462a9c05186f10bc6295c37d853b2461077e0a8829303be2a9c53386f10bca062421b818c83bf0544975827f03be278a3a8d1c106aa0d2c5538a851dd212a47808aa08df30d3c8cf88930fba23ac37c8a9102e64e6a37cd19f110e403437c834b0ea11be68cf88930fba221c3be900d0ea21be49cd47518c4a299a37cc27f13c605549cb46f585fe4702312c55f2171188617f93e289f728b413f89b282e7281c13f8a90807f0024092834f271200fc2b4919f110e1df4157937902a205cc17e82ff11d60bd456d8a2d02420d2c0efc0bb031105ce01f85692712087c9bc8151233e224c3ee88910ef222343dd905f0c5a077c1ad86df04fa05ca0efca2d00a70d2c1aa403fa712087c36f8711111a221c44887bb105a40343bc8053271247040ef803f055e27a49bc8599211a0bcc0fd91ae80a70bfc15788eb0662054402941dfa712087c8e082af11d60cc40a8803f20be18b40298173822605ca029cafb270e2b6a01fc56d15e2145461c4009824a002401f84fb148900fe3238053007e0d3c31092071122224c3bc87dd0b622694144856926f205444d2816f02e2044c0518a2f05520bf41498a5905ea14ec1f4900b03be3a5a310c5690c8e1b7c9c484fb203222443bc8621145d0f8644982a58fba4e6a139c6ed227100fe0298647007e0d3c9038887201a09cc54984a5054a15342b790b914d109ce17e8287052609cc2c585971d2d0e0e1a5916c84e7191c903888f0f5209cc5048383055e4e1417942738cea0a1c3239207110e403444787a9094a0abc179937903aa054428d8629069609ca01fc34f07c2221c448900d0ef213ec54984a5007e1024310c113139e05ba28ac15502dd13ee1f084f9912611ce3ee85b0881315348bd43e18c8e481a1acc1512715014e3238053240e224c3ee85b10c4a2692029c0530ad2191c36f834f27124de40a8901911221de43c69127145d014e36f805306b2282427c838386962a4a1acc6470dbe087c157834f06624e240a88afd203203be089939d1121014e32386df094a40644438893201a1f74077834f00a615342b790b913ca13e41a58a6880a7403402942a5a6f223ac0a891ff14d103be36f86472032221c80684a5043e0d3c077854d0a2e054481a40ef8dbe191c80c8887201a224c3ee84a500a74de447581510a360f7c9f28a68807f4e2410f82af11d60cc456e8151270d00369ea936a80130494323800d007e0bf417f800901de014c1f041a5834e0bda029c6470f3a1d1441881a50ad2402c810928f0d8e1b3c36582a500a627a439582f30c5a07541098a41138e0a1c8b283af041e440c5b5405387d220c43a286df0e4e0d644c98a3921f62234416888b0f6a17c42fe8a41147e17b42f586630baa3fa40294359868a20c43d4879d22ca0ebc2f883590bda28c47f4902313890d661d785f9050e271c3f08abc854b15a481086cf0cd60a2c4f482f303aa084c5208abd22ca21bc5b5428b8ad24a3c39393b6834b20c455c8a3b22ca0ebc0d28b570be20e0c2d986630dda3c042ea87290ada401c99841a5a2ca0ebc37a8b5681df191c1f082fd05fe0024077870b034a15a480590210d8e1b3c258834f1f320bd417989e9068604b420c807905b609d60d381e2834b20c417e82ff01de069439485970b1e15b43ad899b052629f414484f10ea1084e33885f90de2178a0d2c8310df2145441886f922ca0d3c4f48af918c24de47cc8663251103be077888f09f503be10f866b0c8e1b7c3a2883101de15a429d83e90426431c199868320322234449882d0fba102431040ef9062087c335828b069e4e241ac88f711ea2be439282af0b6a4764320833101fe4b748214009860a0c0c17f86470dbe09d41529207111e22344498745106220b43ee84730ad2) (ReplayFast.packedGroup 6 0x45c49bf88250f76478451440f38a861ccc0798b01176a2d9417f811316a60cdc50680a315320a4c13f923c81e7150c39980f3159a2c6417f811316a60cdc4ea82890d1a4afc8478e068d1b3bdc98e8e0c81e7150c399868d15ea044c0798a010512028c91e931d0f2d1a36399854301e61a3444c833b05991a362528543069e1a3427893bb135e27dc17f811326a6321424a89df141611a42d98f310016385a346c4a50e6622fc9dd89af14160bfc08986e90cc222543bb851481e703cc24dc2af069e0cdc89d422f8002150c39981d9137e08bc34684f513c62c7c24d8b5a8d1b2ed462d8a0d0d1a2d92117c0010e66150c4df822f10ce278e0cb8165139f054c72a48d9a1da464a433c4f50e66150c4df81d9139e2c5c4e0864908e20a2443388d8939f1ccc2a188e3937e1ade0cb8165100d08be2a181d9045e1adc14488e327022eaa471c28911c63c04250868d24be294235bc6d913aa1adc50048e3939e278c5d588e318b1278e144868d176617f472f49cf93aa2804505815726ad08be1538543137e07643758b1916aa270c44c80a30512198411782cc938f20dc2c349bf866a0b340ec86eb066a0aa43918633233526e613f87ea93673d1c4378f24934719cc81c49a194621f623dec2ff0f79245e57b8a270bfa245a425c76907ae212a48bc6451215244e34185ea9223154c487d25302b620d4411919292170a1c9a348c18db217f4322890b0e060bf416b88c105b1242e43e8877213a202c2e084bb0362042c16e48f7868e0bfc247932891eb20c441c486790ce1d042c343fb8ce217e4378923a84330d1c10c886887f30f6423283fb07f2117c22c91df26aa35b235bc99d068e056c35b468d84220d2434648d5850e2352471d3a91515237e17f859089a7134c28348d98d2a19d451d48d58cea1a52467c03d0076176a460c10b036212ec87385c08bcf4cdc2f348bf8db20df4874923e8937154c929849b1109067e0cf83d3228922ee0be8e9d1b82035443d43eb8aa242e2079c6d916aa2d9455d82ff01e620b48e093df16922d8c51e82870cea0d2c45d88690fba0faa45dc64920fa1a4c59585f1234503ce3eb882526d6221451e828701e522665b28b61275228f244ac6d9101a20b438187010be21ae483885d4910712947f7486f989e4422426c34b1ba100063988000905f0dcc80c480386920d52400d30f1d811f9e31885388fcb069c12d47e187d2109a3efc0bb1b091f06446880d09711ed6446882d23811e4e32a90fb04fe083c5e0888e8f1b04ac25681088f173eac1be924a8edb19643578fad0bad0a2e14584b88ed70f94340865d08b242fc4a38425014e02a405f475d828242323adc20f04fe4e623acd33501611d46443900d26d61294446880d111e40c455791c88df309f435746bfa01e42f2337c15302e119b615686278c761b42303c1130a29179610f8342855b0aac15645e3856e1b422e4c6270d7e0c422b1c3ef0a69136e26d858b0b2e3ad226dceb70b463d2a196c331065a0aa41a1447f876a3b0a23ac16d1abd10be0ae852b24d90ed618f8eb486ef1724336428b8be20dbc2ea4125a4020d52004c3bb00a90006092800900020d2414586df0e22221c7db830715590a2e14587290b16163c2b685690dbe1c447ab888709e240347db87a318710a2e36f83770516268c87d88871f6e054c42c428d87b62112145c28d06ee2a4418786df0e22223c44688871126427440687bb1f6e1f748f08a2d076a0a2c52b93b906aa054c55083131f560df4360924a876b27a43958aa70c5a21bc550860f0bea3d6c7d5853b14ad0dde36f871106e7221c1aecfb7060f054c9ca428d8dbe1fdc38841df8cf62112000c125001200041a4828d0ad2077a142c6472032224c3ee85c283bf0a140ef8a92851b1b7c323901911261f744438fb7111e20c43a285c304260a1454989a5051a27a4475872b14d218dc183815113162c2429c8a590b36167c25784a908d23d4454383ad1eaa13147a643078e5619bc31689e9155247341898a2f0d7621bc551860f0be61a447ae84310bc10a3636f86472032223c4438fb711261f742e18285134a084c54988e311be22443bc909d061e0a2c52c815325620d54517835702de07cc09b93b9051a0c1c55187c11f5617fc84442858dbe191c80c889304331f7407741df8dbe191c0ebc7f720310006004834900120c3c00087290b1615a40b2835c8003049400486df0c8e406444387f5111e3edc44987dd01de22443bc888d105a2034187870b0af6054c95883550b86000418a831306ae05c40b782fd06060c1410686230c52086410d86c1053a0a8c13e828d005e027c08581d7067e22644c882d906ee1bb44cf41d7850a075c39589e90c5a28ac46c886f06e5075e41887ff20620c3c393828b076a10bc23a8a5303ae077a23ac66527720cf412e41df91aa298c0ac8a8109e2222c0ef84b8885f427491f88bf06ed0ed651588d927720dce1bb8a9e850b233c5138377050a2a321aec1531cd50a1633281cb0dda46a2109cfb7201a12940ab922083bf181c1b9889483af11a434884d10be2181c1b985eb072610ec020889482b312a47d0859b24c902f60a88858800b013402785ee800703d446940018dbe191c80c888f110e224c3ee80ef0efa223441688310e8a1c1433885f90de24f7c10985e106f2))) (q (q (ReplayFast.packedGroup 6 0xbf418186b70f5a432418f8cd68f5b0fa42b984a90a72054433f872b068a0a9c7808a3d1f66270c3db8b2b220219ec05d8189192604847ec82f7041a45aa35bc0cd10264e5442c821b051e1eb4052440988121cb42a2865d0cfe1b640cb896d094a05543888eb519c61adc44383431fca40349d0496d832e2bd417f811312bf332c753491786461902204c9170e5a151433f819712be12944b68887201a1024395834502aa395423f86b692db1b64388495f832e2d5475a8333140246b4545495da3c22bba48bc72d117f1514516486d8b9221b2453c60b0d5d225617f885b238229fa37ac9f70dea26ba310ca3d157609fc310487f96921bd455d47c1905a1fe427887c090270d2418a481180e200f401b806b262647e23e0c7c123811f6e32e848127591f0617e91e7099d1efe87d90190ca627523dbc4810aee1daa3cfc48107ca10923bbc121117d1a3658c8b6107f60df43e043fb96d242f45b0401d8db2000439980f30cce007409284f50eee281c1fd8afb05fe044c3cf879a87f713d436c868d135a0fec57c86830512192c5138675041e1f6c55c905f0a9a160441c879d106208c448b903903621ba48ad479b8db20bfc08984bb102620443df887f14491dde27a8733140e1e6c57d82ff0eee126c38f88a68f371e6c346c4f50db20bfc089868d0f3f1ae436093430e011e6e5138287093633fc55c4797894a2262346c4f50db20bfc08984bb1026203440887dd106e21fc3cf8586824b0074000812518b61ccc57a82ff02261e5c5aa849b14020a245458293112a1c7c77b92bf069e0d2c7014125803a0004399812516020bfc08987b716ca126c506873315320a4c13f88950e3e26cc3464125803a000409284a50f361ede0ab84a50db20a7c3db91e08f371e6c5144125803a03cc000812509e2257c399829312ba1c7c19d896d05fe044c4d08ef713674afc70349a185120a1c4ce496d869e1c1c51489af15de0a1c33a820f0c964d4c6838ad907be407c087495d85261ccc4ae8abb13860bfc0898289112b2254777495d855e0d3c18b832b212e4b8c0cb933b11f228a4577895d21a1257e000801d0e66257c38f83370d6d257e39992c3278a2aec51e82ff02260a1c5a98717112a3ffc7044895a57e3c7470044d3866e41ca092c1250e660a4c26987190e3e0cec157834f0eee0bf417f82f514520a1c78b8d090a0e135c7d247778eee482443780071da9134e44a82ff157628a4269895d850e1c5c78248958cce26cc38b8a2b09a70abc1a783171f3218f40cb84d31d6504963998667024a1c6419b8abb147a0bfc1438a30824b4f1455d8a3d05fe0a1c4d9871714610076000873301e6199c0928a07003a22545ad88a70e3e28b245fc2fd1ff5229e5ad88a3832e05940a98e48912b1ccc19a8a5502e60a4c3f9c1971d190076503801d09ea1fcc36c88a306922252451d3c113351fce15387330dd64b0c19c80570fe6128446093c115192256108828906ae1f643eb87d50f3a20347cb92af10b20c440b686c109751f6e1a389a11f65007650387330cce1ccc27a86d9117e1bac14988a30512007417e835b0fae1f6c41688950e821c0c2c085870bfa15342368b5720c22f82451c6eb1382229c451899b066a0d3c143918d032e49d245fc2a70dd64b0c19c8a550fe6015c5ab84a1118121062a890ed07d51e7e1ad868f0e05007614482a7003a1c7c117c1971d2d007637582d905123a3400e91ca824b0004117812518b64f0454541258e661e7c0928773941a2a64109c27f19fd049615381570dd60ce454c834704261dcc3e981248f3f1294399884105fa22fc1538157094a0c3c375829312ba0a243cf871f1f0522fe1538157061e1ccc37592c306721fcc16b82d9117e07142fe8165234e399a3cfc2110c96055c17e82d705b206c4085924f273a1e7a420c4a50db2055c153830f0e662104149895d05123e0c38f81651cb925763cd899c9083055c37592c306721fcc45f85fd108206c4471c2d700160b7245fc79b152d1fce8c7800b21f91e6e143925e845f000439986eb01e6199c117895d12be316c5aa8335055226fc52a8a5f1516280414982870c96083c00e9235036208c43cd882d238222fc61b422f80021ccc37580f30cce1fcc5b28335055208bc17e8a4e845f25ac4b6822f069e13c48c68c408fe7000439986eb11c61c7c3f982fd14be28cc15382d9032e05940aa8e451986166499f4a5f85fa1ccc38f86eb0552293e1a792f88fe7000439980f311c61c7c52787f3032e05940aa8e488fe713c4399871f0dd6199c1548a55069e0c5c19590971f324a7431e822502a215343f980570372464c46790cf104e3e8c4fb8a7f10624e9a52ac6eb258644bc9c5872714a716849864a4f8dd6199c1178a2b945628cc969422f869e0cac9c48f99253a05442a6822f0fe528ce1438a3c91c7238c3994a31a5a628ae36c882d112a1c0c2fe8b60917f0d3c8dc422f912a20948c940f3800208bc0798a07145622fa516c30f13c522fe27a8543117e2bea515c4f50a8628ac45f8aca945713d436c84710c92161c41c883710621eec41688d5144e0bfc0898a259f1e1c02503c4a513f713d444c48bf85fe044c3bb92bf10de386a44cc55321dd1dde79a91571d4d03ce07987970eee219e5668bb505fe1644528479795ea0bfc3d947778db2) (ReplayFast.packedGroup 6 0x42c4e18b69169228f432b90e5094613c4107827f111e1a34781879d0e661c9c37686a90d5a1db2085c507003a042c4fb84f10a963d1a085c7290a0e003400e86d902161efc25e8a9d09e209fc7a48d131e061ccc39385610d4a1ab43f192a317dd042e1088709111e22344438893105a3edc3ee85c910b20c440a886c1021647041a9827f14fd042e406879d0cae003417e82d502161b1c3768539152e0f641f7862482171b6416b82d90362042c11884bb04fe19ba1fdc27b001a12a478087330ea2270c51e8b6107f6195c13f888d11260b548564751801a12a47808573003a1b643a88a11153a31cc32b837d0ed61fa441682d51f563ba42f88c7512263aac9aa8f208ed709fc10887a70f920e0c42c8bef02a23e7216ac2fd06fa1b643f4880d23223eac0d886fb05aa042c26047518db2194c872888f111a221c449880d1f6e1f741aa909d0db21d44505899d0f16085436083108ea3172484e8709001a12a436c821110b20c440a886c11f3a14e43c583d9152e18967a78be884f7003436c87330cfe1cac2ba85730a0e3cec2788c45169227dc108827a8c0f007436c8b191772275487d88930fba29441a38fb2824b0484272410f8a860762006c1250c4a1d444ba821f021e003436c82af069e0cc40a8876b26d620ac414877b11221c443038b048ed71894087800d0ed525d6312810f001a0d0a3c2c27f235500363a88333001a1e123e0c4f11b011d6e0518792801b1b643ad8a1121ca221c806800c8eb7007436c875b02a2471a3add3790a9a221441388290f3a22443df875b15391e1636c8c5f1402028c3c98a8a8e6b19f439a4625824a25d2087c125003a1e14512810f159a0bfc1a28bab0db22ee4388888d110e20b480691c117424d4c3128b84821f0d1400e8bab0ea21b64199833513aa2ee487d888d110e4034252810f170a4d4c7bd8ba10a9a1f02512c125003a15043a8834f140f065c76147858f0a278e00e87c3869629423c2c1250ea200742a0834f1e79072630591a2838707240e181e28e6b182c3e185d485430a8c15087350f0a06da4dcc2ff13711d463a881258e5a04923a8c9750ea20cf24d9c9a1141a09fc54c4751803a1b6419f93b913662da45aa8b1907f62d84329837d0ea126ce00e8541145925d600e85411103065c75a486d8a7a1c8a42dc68109021aba30dc61b10ed1e6679492bf1c21186e3848f9710d912f662290fb13ed0b2e842827f0f310b0e38f8e48814b186c42d408381060324052416782521da200ec4bd003a0fa40b382cb05861ccc29e81db0a0e065c4b684f108e6126c4d082931d2911ce43f8a3d08e622024b6c197169229fc4aec34f09360a1c1a588bf85263a3a310c6211385202e1a58a3c897b0c3c00e83e902ce0b2c16187330a7a076c2838667097a13c40cb834902a633847608eb31ca61c9c38c87b98b424eba25ecaef11be29fa161c2cb02ce2c0417f88bf18820b0c43b91c08587059c16588bf188213c4399866709462c0417f86d910161ee44ae8b650936044c16184bd036247141b7895f8dd2176a4aec7b902ce0b2c58086d923c122fe0b3801d07d2076c408c53d0e65201e143837885970b2c00e83e902ce1ccc29e86670dd6076c0ec87230a0e0cd45b28b49138613c414482930f6f065c74a42cb82ce1ccc333801d0a7a07641f482cb061e0a4c3db87290e4e14c48638535096244fa3dbc9a106923c32165c16707ee1edc1658c788f6f059c00e853d03b21dca3c0c153102500760b3801c8ed715144b6473ba1be1892337c4f114fd10269ca91cd14510b2e36c866f0e2109ee4fb873b052e43ea0b3c72d081225d44b9819702ce2c1417f81130f662da4165827b0a0e31142788ea5257e37da13dc3e90cfe09ea165c1970a8a257a0b3c1970e5a102433f81670a0e31142788ce105962da43b58fd9153a3acc1a5831d1d811dae2a28ed48597065c3968ce10cba19fc187834902a63b047598e530e520cfc2d08ed702c215840dc8bef0dda0626240876a82cf1cb4204897512e619fc0b38b6903120fa413dc57309521cac8a985388313065c396897512e6197433f854518be201c67190050b42433c0b1913901fe0aa423f8eb5068a0b2c17a4167917e12a40a98349054e3c0454e8215272a33fc3e587cd1f6e09fc3d487810fa628441aa87b705fa2fbc05d867b031209ec09081668cdf054c1a488871122224c7db87790fba19ba3d6c54513c510263d684090e5a1b640cb89b312ba1c44446882d10fe19fc157905f069e15d484b88110a46179619585e50661257628381970db20c3c19e87111d66223427887bb12b926ce3d6840907d219fc34483f70db215cc25485390e220544443889111263edc3bc87dd02de1adc089905f15751eb63d684090e5a19fc34483f70db2065c388888f111a221c44888930f5220344168fb70ef21f7435b89b30552065c396867f20be0d3c84b854d0aea4e244088523065a083439d84a30f831bcc3e0473b97aa27dc39d8a7e90230fa432e8eb519c620447ec83231ef926ce28386d91692128c278888b19c23acc25c8fd9067e0dbc438823d16c216f474046b78692054c337c66f06aa0d5c18186b68f5b10241f48573095214e40a8867f0e560d140ed865d0d120fdc36c8e870e22223c443889111261ea47db877d0ef21f740b8835506ae)) (q (ReplayFast.packedGroup 6 0x19f430585ea93430c443fd90188f871b641be87c292eb474c1f1c15507c525b6316858908520f3424e48c185520b7407c9234917700f401b8428912b0fa429e87a70d8e14c243fc02502c121b61ed8691225210e2433c65b0dd21cd242ec4a90a7240041f4854a907b08543b5480b8ae6499a3f7c21123a61fec18847c38bfa495c75e47c187b64df23dfc6d921fd1ed62d081688f6712048fe47a78cce21b23cdc4a91f491e662d081608eeb49bc31b81da8ed719ec1ed905083bf0f7c0ef46f59f4215c435bc1890a95186e31c825c8bab1b3c20883f30a7112ee8d1912524c9070e37681c305b512d61f481da88e71bcc27884a30ff220b42669129111510261a683f9817637321f1d00f23250b560fd8efc84f70d347fa410b8d06190200ec7bf15990036085827b0936042c13d821f001a0074157834f066220ec2a5852d0e66087c0cb867f0cbe338c320427b85aa09ec25d83e308e62d921f1c2d507c61cb45b443e3803a0b5458c827b09761b64872910b10fd0b5616a83e3096a1eca1f1c4bb14521cb41fc42d584f61b6416a8409053e175430d932914fe0f8c54e461b8db21f243e7882d112647048728c448bab007436c8ba114a2128c37991c1068e186a204c4bb003a1b645668b0515de0f8e3da90e485ab003408584bb04f6141c00e86d905fe2b345828a2915de43941a384a309e2223c4468887213a20344168fb71fe61e2c445840906de2bfc2f881510cca1754363833d1e761ca429c8f490ac20fbc56c427b801a0f8c51e84bb15760bfc00e8b190952042c36c827b25861cb45b28675050e20f45b086e90da20a7408982d51b7d09ee00683e309762aec17f801d16321b645b4827b21ca0d140de4411856210421f1c34909761adc19e83e28d6f0034254872d096a1ecc00e84bb10ce042c9618a29160219d43ba8287053a20f436886e915fd12d625d872d05fe28a41fcd3c116010f8e00684bb003a152c3b987330dde042c32f867f0db2007400684bb0ae61adc38485b307f213b443786f505fe0a7c7938d0b0ed64ca43e4880d0f7620b425a87ef0e061ae40d885f107c612e23b5ca9d0ca622ec88f46f58e1228a4582821521ca194c4438fb7081217240a8866f1f3a0f648b98ad887f31b6400e800d021612ec2b986b7107612a427184e5009e4d54174812b05de3ee479182ff11f22c1487288871f6e10240a8866f0c7e0fcc1fa83f903821bd235bcacd177202945284607a6b24c9429c44bb854e042c00e93b9097603b435b86eb0672181c25093250e5a1dac0cb879906fa3aba3cccb6118de4f0454b476b97422ecc5da84f111811ade08580ed003a1adc00681970a96042c9dc86d903761dac1c7871126be31ca3b5c8871f6e223c84e801d0d6e1ccc2a584bb0a0e003408593b90db2065c0dd876b071e0b543cc883b0f360df47d58f690be21bec2fa84f11e5e3aac61f479b860e2a5a3ccc01d0a961ca476146b78e661a2400e854b0976141c08586d917422ee427887111e8e221c448889306663edc3bc87dd0d6e2c6225dc10b001a12a425d8607a586181a25dc00d0ae600742a584bb1f42076c80083f522020584095819727191e4e06c910c872349141c883cd0d5d0fe631f83f307ea4c0c015410b803a042c1fc834306760d3c396800d0e3e435c24a87930a0e0c3c3cc87a7094613c43cd8f730f7f2c042348ad88f4f25b4620479982160fe419d834f0f26141c00e8acd17420bfc08984f10f861e623c9c10b07f20cec1a1800d0ae6417c31b871f03b51dee1be8d7a8ee715cc0ed90010c760fd49d743f9803a042c1fc83350a961dcc3bd8507032e1e9a3bdc3f902160cd43b98507032e00742a5877b13c6028c98f86d9188a1e4c53f477b832e00742a5834f1d851dce25d800c8ed7141c0cb877a87f30b543b5810b067e1c7c0cb810b067e00341fc85070ee61e9e98f89f68ee7042c19f872d001a0fe4283801d230605443b98b191692028c3e0477395861dca1fcc3f90c76076a3b6c71f1ca91dae085833f0e3e0034085833f0ed6141c0cb876d0ef74c7c5a4476d832e273a3b5c3f90c7619ba3a8c0bb069637322f3c8cf0bcd1bd62b984a924ce1394027812b05e206bc015468d8f520e0a337c4a90ae614e2085c00d02160cac1a78f990c4b065c25ec5231d6912ee1a7827a87f312a430342e1807600e416e410b85aa042c00e84bd09760fe44e18a3d04fe0b842838b4909e23c0c310c72d05250b864e18a3d04fe0034254872d05262d9468086750c0e20f455d8b6105fe1ba41708eee87f300341fc86210a0e27dc278872d052618945064621933a12a43968293141a237c4d089af1a02181a1fcc7090976007432b82110c42141c337827f0e5a0a4c78184f10e4e1ca462086750432217483e869507f22f52337c50714fe13c43968293153218964d08f028c430034254872d04260a4c54c89a11a02181c51482ff1619181e375805689771cb44d984ba897b2c644ea821314a112ee39683fb85263bea085c10b05ab0d24405427b8ae620ea085c607001a1b64085827b0e0a194c872888f111a221c449882d1f6e1f7431082d5112a1bd48378a2885ab15cc25485c9081205447ce853907b20b544d7932913390b561088c23108a28a433d8ad884f72da45088a9d13722c12085c2a7003a1b6413d83fb0a0e) (q (ReplayFast.packedGroup 6 0xfe41ae8a2d167a03b44f7932704fe0f82516c15301a61bb41fc8a7306ba1f469ca87fb264d0d7637680d307f229cc36987d10caa27bc1ae80ed167912ee36986c70975034e0698b1e93c3223480c40d387f2034c36984f5062b153489a40d395b213d41fc86ed0da6034c18a8b2d0d6f156489a43158da61bb41fc831513d2034c1a2857b0d061bac3998711111a221c4488893105a3edc3a087dd0d6d1c561f485388d6f13d42c0858706ae1564232827d14c608548d6831113c21aec51685d281a70c5438a8ad907f21bb436986b701a62a3410a89e9068a2752069c6eb0af61ccc34186ed0d8e2bdc1f7853901a62cbc240854a965f0fbc22f85bb0d5e19742a540d387de15ec353869f08be1164886894701a628fe212854a8d6f1bac2bd873307f21bb45ab8a3f235a1adc4e2471589ea1c541fc4b2b8a9a160256cc4f50af61bac595873295030c9c2909361037e411a3f3d36b201e444a260c031006a130218ac3f9062a000400684f50e2b154c38a43158002003427a83f90dd61ccc33f8a810dda1b1c56c8347042a467c44688871122224c4168fb70e821f7418883150d7605447e285f120de16042c383570a9a119413e85d30d5e1f9c5014ad98002003427a83f90dd61ccc33f8a810dda1b4c1a5906f16562b644e286f10cbe1be627a8711111a2244449882d0e821f747e285870df24e6a595c67f07f21b4c59587108df317c423286f8965722443a090650b012a065408b1f8002003258ed07f233d2a063768a9f09ea0fe42bd86ed0dd61b4c5528aa1163e2c742a985570ab22a3454086f514c52c7e27a854d163b44cc8cf4b0d87f21b4c3884aa58de2191c2fc927887f31bb43758b0d0e6619fc55283f9142e2c741a2834f16e2054c58c4b1d8dda1bac586872b154a285c13f8c7f1852003427a834b1636141c2bb926f17ea21046314b1b9d823c2c148900287f31bac3768aa5161a1ccc33f8c7f1852003458d84f5163a1cac9c48b71068e2c7c0a888d918c615d42b98bf52202141c1fc4b1f868e31fc614800d09ea054c46c8e6918c615cc2834b1d8dd61bb4586873318fe30a40068b1b09ea1ca458e8b1f02a64e2c5b84b1f9cae455c73a4b1d8dd61bb463f8c29161a00345528b1b09ea054446c8c630d6e2fd488080bb1b52455c6ee46b78dda1bac36386b715ed2c6e37686eb18fe30a4586800d0a9a154c2ab855918c631345fa86f50e652c6642c827f25591bd67d0854b0dea1eca3bbd1530a95133e36987f9105a133c3bb8700961b1bac376800118512c2e6128c310bea30aa3a1c743184d2b366198c350bfa30a252ac88f10620eba520c6c70ad2213c298419f94822b645bb8b3f033e2d342518acd16c613bc3968b7316ea1bcc2c08a55106d067e56c8b770e5e067c5208ad916ee2d8c5858b590ae612d43968b1d092a2dcc23892689617067c5978b3f07d640344198b3f16ea13d4929419f94822b645bb8b3f0e5e2d8c5ba84f5033e2d6425290ee833f2b645bb872f16c62cfc5ba84f50e5a2dcc2bb8a41096a2c740cb84711dae067c7694a4195b22ddc59f8acd0e5a2d8c5b98b750aa6155c27a8b59169a12d458e864908e2161c41c883111aa290257cc12103152b6659f8acd16c62b6458e86df0e162be45a68711110e2244449900d0e821de43ee8b0916b22b2c0a88171013e2c342a68559165e4d4c1a2835716322c2c2c34b1984fa1a1c9e183e908ca4a8c22c8093073e058458b8b730cba1e7c35792cb1c7206e258bc6890e652c3659f8acd16c61b7c38888910e821604585c4f516e92c262a9919495ff1a1c22c4af9959a2d8c57c8b3e95b32cfc8898887201a2b645ac88850aa62bfa582c3c907552c062ab91d095f715647da4ad9967e444c448874107ee1c2c57d8b2f15b215cc5668b630a96065c2ac8ed895b32cfc5a68ad915fd2bee59f83f715f62bfe0008b6295f71c2c59f857b0a963e845a68af98aae44da57bc3ef0aea14c257ac0f901260582578c6dd24e10386070829a95df40a446a4ad988ce15547d7457f88da191c2bf870d2031295636c880d105a12e450886fd06de29545b54acd80022cfa565c3e90cdd079e0f39062958b09242e745dd81ae1f8c2ee80c2958705147ee4abf837a42f239fc01f00e6046a361c7070e7e129c361469d8d3a4cd255ec1570aa24aca2adc55b21c12aee88590bc9567088c96e412780ca049a33ec6590cf909ce2d982728dc71b8c8e7479f8cba1e7a557c6e31f552a76158913c8dcb19443724a9780ea1862548c48108b10c661a2831894bf15a4810436783b63e841b348cf94be42f2330c661119d12d629e84b489a30df42684a8b8c161762541c5f50f7e48b47e24a5f8bea297a0acc56502b1134623384d094ff191453ec5fd14224944339846d0d2121561ed885494bf442c7e24a558be243da145c28b1f89294610a8310949f44743884a33981a13cc6014a3188ca1aba35ec6bd20b528b62f88fc4945711b434a48a7a346319a33ec67d114d28a63409184851b194c1464a2787de159c29c481f8c6e10a23c7c81f0f1d289638482110c962112508c6d724c528362388ac490cb17e443249f7874a13aa123d3c3075108de11b82470c81278e331904300560e1c21049d58e22054c86d49cf8cb2179e37685e6937316d499649b3839621c420d8256935f) (ReplayFast.packedGroup 6 0x75c0928c5d16ce063c5db837d07b6064480c888f213a40c4371840503620d640518a0e86b3197c9c5833326c10646382820d15361dac4439018831f19fc36986c51fb244441068a0f1536406413f868d111d04960eb812301a6017432690bd111e221c44890310efa1d04268812516ba2914590855916020d2c05d8b51031e0544565412581a6017432690bd111e40c426888910e82221c3be812306b204942ac8b01069602ec8d6818f02a24e2c5048acb13fd04963638baf0ab22c041a580bb0b022e9c0c884ed0ae604921acca590346197402e80d3217a22443a081230cfe2c0454986c70d8a2a1c2b990c924dd075e09184db034619fc069805d0d8a305460f8b4314f2156432691ad15e227cc23391111735048e26d80d300ba193438285ad02460f7c0eb83e10c02307c5a18551217a223c4438f4f201a27cc1ac85188c03048c02e80d30c9a1b4c39d43e18246136c069805d0c9a1b4c53c83e11535075e02e80d30c9a1b4c0eb41df842a077a091c05d01a6180409146bf8a2e1b048b146018fee42f2091c12300ba136c0d180d30dda18045e78c1f168615dc2a98a79031246b45cd89f306b2441a300c12309b601740d186ed0c020d3c5b38b330aa615dc8a18189164118ae8d68a688c0319fc39593530a9a2ccc9c486008247017426d874f02461afc4ba862a8d7f129426d874f00ba1afc069462b8246136c02e862b141e2c1c4ff462b8246017426d81a30cfe034c362865f0e9e42f4443900d1f0a0f647f28b67160e2d42091c4db0e9e01740d1867f01a61b4c3628c09179e129c31589f30d7e2d0c82b81228d7f056c35f85168c5718ac1a58a788c57136c3a7805d0c5641bc53c474f8aa61574621462b92ea0172300c97513c9136e39881a2824743845cd405d83461cc4375805d16fa18040d181230c550a5e0c4854a82471bac63d82971562068c2b984db180221740cb80bb0ab244046d4405d8dd60a5c0d186ed0e6231ec02e854d0ab2155c60086f518ad017637581a30e620a5c37686c70e9e315c2b9805d101613943c78947032e30d476584b7083237ea02ec1a30dd619fc14b8c5724de15cc39886ed05721b2436391570f4604bc0a7814302920bdc75484eb1c663f3484180eb02463b743b781f700b91e8e8ab81a30dd619fc14b926f0ae61b1c288876922320f2476e8c831d9e13ac2ef82f11d111e3e2b991548e9f1bac0d1873118f60a5c3008c35098613bc2839155156215d43948c01087f10248f68ec0852f1bac3a78b7d18da2ac461a829718ae15740ad84a50a2e20ac3e7843e852f1bac636874f16fa056c61a81a30e620a5c63d855311b11d3e3758c6d034630d406986ed0e9e1cc463d8553052e220c5e1884118021e0e2bb8188852f1bac63681a30e6231ec2a98ab10c0230d406986ed0d8e13b414b878318010a5e61a87310aee06242718bc30a82251c14b418983121eca3c1c5530d8e02ec1f5882710561ffc3c191148e9f1bac30081a30c570d3c62b8ab1186a4e243988a1f18f6141c13f84ef16351806375927289b71bb437585710de90a5e1be8f6c84ef16b4512888f2179068e375827703460d745e741a38bfe068c4178c1e83470a5c0d186870c02034c37586c50ade23ac42480b506ba30c485e888f110e1ea48068fb709b61e8c5a144db868a1a1c82b89f314f2083c1408396852f068c37586c706ba1ccc52f8c1484ef034c300864d0da609dc61882970e7631a214bc27703461b1c52f8c77155a156405d8c310c02068c3638a5f18ee034c85e888711221df43a08b010b02314c2768573159613940a88af884ef09dc06986010c9a068c36986c7052e2d0c26d8a5f16ce15643c744db8c9a1cec5ae429781a6180414b81a30c021d3c069864d0e0a16b4363834b105e307c52f8c150abe18ac4f9833309b520be375835c8e9f034c32686d30d8e29e414b873b105d0a5e326855908da2bc213bc74f04ee06de0db8c3084ef1804069867310a602ec1a68215050e42f414b827690a71bac1ae8a78905f2a6c52f8a928e9f1804369874f1fe230c23a7c55901a61804326874f0f1f11b442992068e9f2ab406986010d171934369882e8c031bac30041a38dd6068c300c35d1869068e06986d3034630c45cd8601182a1e3c53c867521ca223c41887a90aea1a1c32682870d1641a44858465185a17c43a7478f973630c4069864d0da62f3c53c84690d172bbc87246019862034c3698601179e157c33984690892441c4f9815102b64e2c5a1460187ba1bac36990e5110e403439986d311d60d140aa851b0d82293c1a78b428457157484941a381a61b4c0d1822b0bfe1a2c300800118b91a2e3268001176e2fb41be90e520664ec2300c0010a0517fe375857b0e65140e37586c7097d08ae0d180d30c9a31a4115888f2062000463b8bbf01a61bac363857b09a22ff425fc54b15ed08ae85e80d28347034c32686d303462efc86f88850aa606de0008c768347034c35f919501a642f415c86d30aba154c0d18001176d068e446880d111e40c484e84a50c9a1c141be868b0dc62abc8e484bf0972068c30085ff045604e40db878f0a050fe6557909b20310f8625285512501034e06986ed15461bb406983f9142a09fc1f08b0c87f32c344438fb701a61bb40768b6f060e2a8a1aec0010e65034e06986ed14e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc2838c0b09e61ca4760834b14f51d6e3758697054a4a2c619474f864e4a3234bc23300ba034c37586d3069e03b434b883b0a9a15cc0cb90bd11221d043a78a71101229b23a7c50706963b04371850f13d91a5e07682a504661b4c3638a5f0e6229dc5cc875b13e111be237938a854b1bac02e80d30bfa191434b82a514f51a5e02e823301a617f434b90bd111e20c41a780ed21ae265c4d18a5c8dc743ec8358fb288ff42f444887410aa62022119c05d01a61bac371847f04661cc42a28a6f14e242f44438891201a1d042a98a71101229b40cb8ed902aa15dc28c83df14b908ce23f823314ed11fe37182330dd61d3c398854508fe065c75a834b20de0ccc4f5447f832e0d2c0aa847f1ca91d3e1a5906f01da27c2371c6eb14f61bac11986e318651cee2a98ed88dc70d3c39886b98a8a065c1a58ec28467017406986450bfa08cc152c90b050e0a94434469780ba19d406985fd0da6201a119c2330dd629ea119c05d01a617f432286890dd61b4c35c90bd111e20c41a780ed132e0a2492d90390d2e29d4311846513d2477411946b980ba034c32286890dd642f4447883114960e443718bc70d7215bc39946e3911e20c402e80d30c8a0e4435c854d02aa441a35cd06114b90dce1b990bc83470d240d1468d8de63e9a1c8c6730721178633c85e083af16b40eb46518e1220f2315c88b22a22c02300c6f1119d142e557909d10fa13d47e286b921d513de0d4822689731b0425c44db85fa0d521dac3b5155d11be5409388880b055428c43e38c7e10821d7c5590b010c662ab87f082b301740ac8b1f02b22e4c06984050c9a01743988b990bfa4c9c4478831075e292a0acc40507c6034c36384db162613dc0ac8b91217a056c443900d1f6e145c39e846f0d8218a418c41598d8e136c27b83e31626017420280d30c9a1a0c3698159171e1bcc279850b0aea2dfc53e8b9906924c9c83f87d5106a21dc1ab85850dfa09f423285f10ba6274413f8a4a8a17017426d857b0d8e0f8c58980d3080a19342d686eb024a12fc5bf41598d8e136c1f18b1301a61014326805d0b5a15cc0ac8b7f024b1c14993888714961f4410a867b02a2049482844f78a9a154c2ab855917222e3c0ac8b7e89b7017420280d30c9a1a0c00283e30da61b1c27a819111221d0426d854d0aa6155c2ac89e9068a161c232850b09ee2c4488d8a488a17248c5cf8123170513de0ac83ef162a293429c81510fa1136e202805d09a313d40698409a2660642202c3e300ba1bac3638b9d16460004006821b080a24445d884090e52296c25f8b8d017611ae21f933d22ae030c6d4443f9dae47b46ee44098a9a155c2ac8ba902b22e32202c05d0dd62e741f18b230002003410d89e90a9a10144878bb0880b1bac02e8b9d07c62c8c000821b0d06435c9378b8d0a0e0d2421f8a5a880347b420443e38dd60f8c5ce80010dd601741f18401173a086c00687971761100602e86eb07c62e74341800104360034363854b15ee2e342ac8581106e11cc5d485730a150f8e069846b08020d3c4f4854d07c642f2200c34f08d61a0c02e80d313d2153485e888d112211cc3a08405080227a2235c05d01a60d3c34189e9217a221c448900d0e8215342358b9102aa11be28b8519094e0f7c5c7935316fd11ae2a6926f0ad22e3c4048b92880b2e7c2b6800d04361602200c54d0ad2003410d91332179059e0a8881282b305648d189f702ce49921fcc37d2226448c7f943e18bea20521dad09b22250e462fe8c7c86b318140f79148843713d400641d78ca23d3a0d1c15310262164189861f04360a842e041918c9a481a0c7c165080e087c12e412587b214e2091c3a513ee46048f5812b20b9017626d812315360494069868b00b9048e091818f182a01740698125217a22443a088871f6e136c0d1867f0dd61b1c36281911fb208343c0419197362bec25f8bce831f01740698125217a224c3ee88910e82223c818909d0246136c0d1867f0c9a1bb437586d306922c041ab827d031e30ec0eb8baf0a820df426886e303222f942bb83590cbe1a8c504845908be08b44a391df1af50d6613e8391032e3b220ebc05d01a6049485e88910e822c04091818f1876258c4b381a30dda0ae436981d70f062f920ebc349217a224c3ee835506ae07cc448874103ad063e092834900ba034c85e88930fba0d5c13e88871f6e223c81881a30cfe0ae436986c5031e0d640a893951026216410689a51fb2197c320819114b10d661a490bd11261f741aa835703e609f44488741111e40c433f8f9d159619bc0c8892712562e2c0ebc5590b0644d4235846f09ee4bda0c8c3d90c6219341be83f9080217c4518418f824a017406990bd11221d04580888702a63edc9ca8a86824b048c26d80d300ba1934092818f03222ccc5ae8b430aea481c448874116022d4437581a30dda1bd20c8c05d0246034c3268191182a2f9490388910e822c0461d834f26a5064626d81a30cfe034c02e864d0dda1bac3638191032e075c1ac829795ee15d414b43598cfe2f3c49f893d240e22443a08b0117ba49bc3bb81da83af14b429483b50e55064602e86c72716075c1f7819083af14e42ba81918c5627920c7c12309b6068c33f86eb0d8e31744b8896f17da2d9c86b8af70aea0fbc3bb8538824b048c26d80d300ba19340d185ad0da6) (ReplayFast.packedGroup 6 0x19340c8888f213a0dcc27a88910e82161c446880d0982224c3ee8779068a15ec37587270e661a2414b8b27120e28d483789bb06ea2c445658151157e05c49cd8359060a033482543758cbe0644446882d101a0df41da844b0dee1be214bc12500ba034c0c8888f213a223440688930fba13d444887410d121b4c32683730b0e13041ab835501a20d641828297118a412c3d8878b0d821fba1b9c37b0c0616fa14bc68b01a508ce02e812509ea034c0c888910e82161c23285810a9a224c3ee888d105a19341a2857b0dd61b4c393873304662984594906f042a27741ab89a104fa1aec88785d28467034c02e81250322223440686010c9a13d42bd86ed0dd61b4c0ef85410466067c5478bad042a0df425c89a08467017409284f50af6034c376815906fa0ed42f891a31226141c4a38f688433077c25f40bd81a6017405c8125032222443a084f5075d02e61a781a3043215ec37587330e521564216805d024a13d423580bb1512291c54a81970dd602ec47280b900821a2439487270ab210b41a2805d024a13d42bd80d31dae4cf411984650d4e1ab41e985851f9e3f2c2888497106a180c302812f15963e5c05e87b0846715ec2ac805d024a13d476b933d017602d437686eb0d8a3b4c233843314b63b3c1f48acb0cba3f644a392a70b4210943c38241236508660d1834f068a15ec37686eb0e4e1ca439982190466077c5d486f5176108ce02e812509ea15ec37686eb0d8e1b145ef8a6b17ce2cd45c683e91fb22b2c32e9131013205440cb816116320c1c07f89e723661f3427582410e82251c8cb8586843315ec37587290e4e068c02e812501a61bb436986c707ee0df428585f10bea08645fd8bdf122617b44a382f109ca4cf48ab80c31b423b2a10cc4bf114e30f20efc1890e65068e09284a513f60172092c1250346034c10c864d046601740ef8b3b02b60dd20efc21901a6017409290bd11221d04443900d111e1d14119855303be11fc9298b3709da0a5c59283df08090a5e119805d01a61b1c2bb926509c6067c1c986f10bea178451b41df8aa6056c35f412581a608641b981df217a22443a08297024a2f1c57d8b90824b0a5c4438fb7024a29741838400824b2234416888703be100402e821906e6034c32685ad0da61b1c1f08651024a05645cb85730bea1a345c743e18ab20f8452541df8802068c11986eb0f5a08641b9829703be1b4c281843f0d6e2f3221fc43f068a100410c80d30d8e1b1433f8fd9041a1ca41f4853902a2436c85e450380ba0dcc27984ed080208640d180d30c9a08cc37586c70d8a140c2b98acb09ca04ac0b080990e6619fc7ec443f83461bac41d857308020dcc06982190c9a017428184f3087d140e53684bb82a61f4221fc1a30dd620ec2a6837304321b4c89a440180ba08641b9829703be068c11980d30d8a2d0459c8b250cfe15641f08b131fb210049378507166e13cc51b91310ea110063948b25146e02ec2ac843f0cee2cda1f0c64d08ce2bc21b9c1a314e2068c1198b3b01a60dcc10c43758fa229c214bc1a30dd61ccc10c829701a60dd41b98a6e86eb1bb42ba818906e90a5e0ef81a304661bb437586c716820a5c59c437982b64664360851686eb068c28141df8d12068c37587328347034c10c864d046601740d1873116820dd499341a383be017410c80d30c9a4c9c1ba837900ba0864069864d264e221c1ba81a30b5a1b1c52f87311732194453b43798e62304a1bac88f1062077c02e82190346034c32686c722ca0e445378a5f149509de3988b4083bf068c02e821901a608cc36981df146e19ec3988b410bfa201a0efc64d0e0a16b4993888f03be09dc3988a7684ef16b4382864d264e223c0ef88910ef220c484e83df0bfa19cc13b839122921a4c4228997149606c413e820d0cd6096c04f921283470f841bc80d30432193436986c703460dd447583450e62304c513815121ba29da1bac7311799068e06982190c9a0174993888f1062459452e805d01a6086432683e1264e223c84e8ebd006a20c48b285fd11261f744438fb706f20ae436986c711d60d1453788c914be292c1ba83550606068a1f0c2190466017406986d30e622d04388888f1062459451b437986f208cc51b837914ba056c06982190c9a017436988eb068a4c9c88f88870d8240347db922086f30864119805d01a61b4c1f08731168217f4143867506f10f8606982190c9a01740ad87d084330f8439886eb14f608cc5a280d30dda30cc56686450432242a1f0c6eb14f61bac1f0840117a21bb43638733031212fc06986eb07c210045e886ed0e6606245ce864f184208cc5a282150e1201742d68c170a82154c1ee8ed90e7a455c413882510563de4422882d0f9e13cc33c8863181630bc35d84ba88030f843758233168a01740698a7b184215642168709042a02ec33d8401173a10fc605851d182e19de5659101032e36a228ec34d0ab2147221fc4c309e6141c21f44018b5a193c42a90c287c315343758233168a0f8460b84010aee2f441a48a7b0a3b056c1ef8fbf0efe208c7cb851d0d823e42200c6eb07c2305c02e8c210a9a302c90884f321dd0f8602e86eb184208cc5a285750ae6141c605834909e61ca43758bd104662d14760840114f50a9637983950cee0f82119c05d0dd608cc152869718661cc40cb8c210eb6)) (q (ReplayFast.packedGroup 6 0x6dc2bd868708e64d4c7d083450e661c6c38b8b1914364b0c3dc4473850631a4237847315ee06dc62985570af6141c8dd8e871dad11ce629828318d206dc2bd85270a0e46ec2ab8f7888df0a0c63481b70af611bc2b9872918a6141c8dd83491cd111be1418c69036e15ec23f8bfd08de128c1f4847289470a0c63481b70af619bc6298507237639d223fc28318d206dc2bd8f9d18a6141c8dd85571ce911ce5df849508ce39c2237c559036d0a0e0db8553155a11bc0db8987130611cc5bc8157272a1f347db88290e821de43e98abd0a3216042c1816f02e20d5c1ee83bf0272033c141904a88e706dc2bd873308de065c0aa851313122614239882b0fba3ecc50d833708fe1ca4756447fa58619a47628e571db20c948028717207d11ce8c98c3088df0d2c556446ba412001a225c141236109e699487c5210909c613c862304e111063348337043e47cc391443fa0fe45ba217c68708c50c9e40689c6854b0a945b3832718ee4f0454d4359878e0eaa193c35915360a945b38153272a1f3c44983268813017431d83f50bc5101631385388803017425485730cda19ba0c8c4af096218c40c843fb8abe14621fcc5ad0c9a413c85e43e18b6a16cc30a43738c3e0c421acc72d18f50c9e8cf8c1e863b08140e742b5856a088c19842a5832e0f84152834f19b10a961ac8327055e49dc0cb82a5141e2a6c13f832707c218cc31c8225063a3a3c725929f0fc64e4c6cf841902ea10021acc2a5141e065c1938a9b04fe0abc1978cd71c923a343198639044a4a7c3f190b11b3a0d640ba84191c4d0c9e1528a0f12e225bc1b98c5d02be057481b83fb064e0c7c0cb83f9153510060cb8e2887f70fec33f837318ba057c1f082a512e225bc396905f032e10bc02e918887f70a945078c7715360a041f08197117d0dce1528a0f06e60c9c18f81971536335c1fcc27f1d1a0a4c2e785bb1aae367405180bb176e14dc5f6437387c2281c1b98c7b054a283c3968c7705120f841fd83730e3e31ea1b9c2a5141e2144443900d06e50a96152849b18f50a9615283e186962a6a152c70b069e20ec39281970e1620ec10f82af06620a9463887ab0a5a151476143af8ca645da152c2a5066e31ec85e8887201a1ccc33f865f043e25c44b7834f055e417c198837318ba14b40ae815f206e3f921b9c15506e6146428b83df094e2fb49a98c4286e715342af8f7b17d90a9615782a51606307c089821f065e4b8c1acc1971be10a964b8896f00ba0aa49c5938906660dcc5db866b054a4b0c1ac88c086eb0ccc9c582a9231e491c87e4373854a25c41b98c5d07ee4e24334872702490a96152873286e74e2c0a8805d07ba0dcc31786690cca31ec63890bd110e403428d84a122710dce9c5815106e631ec3f38c1e86e7017419983f727164e24154897112de4b0c7dd8359837e40fa18cc08d00550a9633f89710cbe0ccc4b782a508de31745db938b043e4d840e58c7102a206c43279249183d0a9632f833327124e2c02e897112de454c8599041032e335c4b8896f0b4206e401541258666049214bc05d007600e416d41df80ba238a0c8c3f507d2179a092c05d05520b8423740d383f248da05ec335279d02e63fd8a5080bb0174375835d0249017602e80b9024a02f4398800d0a9e13c425190ee817b0a9405e805d024a1bac363819101a62bdc58f81598af6152a069c19100ba049405c84f10de6034c37586d302b2077c1fc8b870c020a5c00641df97f62e342fa92570f7d056602e8125017213c437980d30dd61a0c0ac87c307f22ffc39883190019064602e812501721b1c52f800d03be1a0c0c841df80ba04943638a5f001a02e427880d30aae102405c805d024a1b1c52f800d0dd6034c37681df06e62fea14bc05d024a02e427886f301a61bac369873106b21f0c1fc829686b31cc402e8125017213c437586d3170e2e345528b8883bf297c2ba81de817b02f4341805d024a02e4000800d0323155c1ac40bd80ba049405c84f101a61bac05e800d06ea319c0c8855722650dd605c80bd00ba049400680d306e717d431542a580ba049405c84f109461bcc06986d30d8e0dcc1ba800d054a0fe42b083af0ff220b426686fd14220e4c2f8891307c21cc463243e18e62297c5de43af81a60dcc369864d13c10dd6278855508110dce1b9837486fb3b041bdcda5030238ba1bac37501720174092800d0aaa13c425186f30e52133c41b858086eb02e402e8125001a1554261850709e245521b9c73100ba049458f86d301a6017409280b909e210b437986eb0aaa29fc14b868306b311cc41b8b00852f32041528bfe84670f945484219843e0ccc7e141e78cf602ec2ac8440834701140f340bd8002049205cc05d024a2c7c092805d0dd615ec27a81a3017202f428385ff04662a2461e90d706962f7c76080bb23da0862119c67f0e56153402e84d1024902f62bd86eb0e6608cc05e935300ba049427a857b01a61bac362867f24de2a545f38c67069602ec3788219150644c40628bb1012e1402119c0bd26a6017409284f50af61bac341926f152a2f9c05d834b0432030c06a933d1d8108666e691571b3d02f6069805d024a0644448874109ea15ec3758b2b107502e61a781a300ba049427a857b01a61bb437586c7017206444488741017a16042a6823304321b4c069805d024a) (ReplayFast.packedGroup 6 0x33c643808b01ae02fa309c5f30c561804668804519ce337c1e08ccf03e200cc30987490f2a334467381f10b66251c905920c8c274af46708135214918066518601190e184c2dd8f948c27180467385f30c6a18f42d9862f0b6a1344357858704b6284c30f8a188c034d2420d8ce28bef335467386fb0bed17ce67385f319aa4b8495e8ce10df617dc2698cd68bef18d431784d10d5e06da2f9cd31058e335a2cec6ed244d163669684331a49153e2d985b50d56184a213d075259503e633680f9084e153c9768ce28a9f010405a86350c7616cc2db8c87005e153c06492bd19c6335c67086010e96179c7668cdf08ba33741c7937119aa10cc1fb8ce702761bec37a442781f202d433686350c7617dc21392bd0c021d2c22e875b0b3a4b2c20c86f90af6163426586970be51be603b92fa8b3b19b405a84270e9616743ad863b0c0218d422e87510ebe19b430092bd0ede05b46468c8b0df232423b7c66d0c024af46568cb3195e1be621986f88eb71d2c95e86cb0ebe138a3a8cc8902da32a23a5c5b3128d167633684270c02331c05a8cc50866167496546f9898a15f42f9459d998a18ec33686010c6a117495e8cc90d9601dc03d859d2642138c66684c50be517de2fb866c8ddb01ec96545f781b64a9496540f98dda03e42fb87450cda1d2c69a8183197d17de33685f7084f109c96545f7816a19b431a863b0b6a180422f881d0bee1a5e34b8d2b0866348a2fbc66d257a16d440e86cb09c611f426585f30af616cc33685b720ea0e322f9c5a317a9132e66084cb098a131c65d44cb9a3e132c65e447d827e46c207cc6ed01f2010405a866d0c6a18ec36585b30b6a339465180310df2117c66f881d019610d466e8feb19c64af46708c5109c604e42628bd717b2335c38f8bdf0c9a1b7485e888f213a16fc2f985f708f91d2e2d985b7011a106c8ac93648e8b012c07f83188df3180467146ed9dfe335c67185230dd91bd62d985b517f22fcc2f985f720951bb62c5871f0a8903e633680f9259601ec08c4697886a10dc68e466d9a3619b434b46eb809245e2369c25b06851afe20b854a8d6f03dc81b4697832e336a345c2b91f7119de20b87648c070124301466f8b6a16dc1ac466d8b46336a18cc5b90b6e00dc18c462b83f6414a313c68f036d02ae04580aa8c3f17d42f981b68c2b18ec3179295084a4d04055460580f2064a1cdc0d50735180e01c85b90b6e024c07c802a8c0316cc2db92c88bff4b3c65145e785924afa2f1c3d7041308241f045e18e3e335a2e7c5b30b6a4c122c3cc8719a608b466741cf839e0b1c12e458584d633422aac1ff03c5153e7ca8ca287f707bc0f98cea87bf0f7c1fd454184b60cfa281c5b50b724adc90e4501880a1522278cd1d1a320ff464444dd8e3e14c2269c5b30b72090c10081ce89a3339c9838cd2899f169c86044cd99e216f468d44278c7616cc31785b7079a109c1c744c181fe4bd225fd33d07a6127225cc3d32025128e32a9326892700344a244838a8a152424691f888ff09fc14488da88f31044368446f8ca61b542fc926b21c910be7bb8ddf08663dc220ac3ef085d0f1e34383e508c50e8603480650a110e7e1e483d308b10bbe1438fa911a909ce6b38d7905ce35ca0acc04b009e13aa088c66b2115003e007854d022205645b285570ab22d3c59884a91f3a1a1c13992a3221a024c87983c684e7290c5b2827307420e7c7ce81511f420fbc34384a91232245423282ef093e14f420a840f16f6065c5a091ad0dbe272438888910e821de42c3816f09da4b3c27286410b4203fc41042ef9f423e7413984a90906038c17783c7a67a1392177cb6501fe124c1778b410a961c5c0db92d90da109ce1f786871f3a11643c9846282b311bc088c34f001f11fc251877526a612fc2bd855914ce003c5ff871f016f065c1a58eac801f128c9a984bf0ab212a400790bd22de2fc41398ada801f12fc251847326a61564533857b220212e44488741097e128c9a98559127215ec3ba84a90a9a061c0078465092a110c207858709da2f3440584e5078e106426e8df3096e3aea007c4a326a612fc2ac8a67016e061c44987dd11221de42398937127615ec3ba815102b20fdc5e68197001e3afc1aa847906ae05bc0f9880502221d2a0acc70b02b112fe251847326a6440425f8beb153202ec25cc197097112fe239935322021dd42d18001179a476c53b44b98696367a251c4a30ab215846208001180d128e25c84a30aae2f6a25cc4b90a9a3dec5f544b9894600045e644a38a9a3dea23fc47f169e155c2378b6488ff4d4c598846f0ab22d92237c0011681104e31f863311750a0e1f2841306c21172072c0dd01ca40920dbc28318d211fc0db857b032e11bc5df83e903b6314c28391bb1da911fe0db857b050631a42378811177d11be25184b914360fdc2378b79050631a40db857b1312261425f921b08fe460c83c44bf88de2de41418c69237e15d425c8a1b014606dc1fb857b17fa12542338d7f23de3b4225cc4a308de2de40db857b09a61cca251c46f069e2de223fc46f16f20a0c63481b70af626244c2815f02ba40dc2ab855918a62ff42548f8d15ee4cb438b873288df054c23744738cde18dc937446f955a0a0c634846f0a9a15d43e38bfc88df11bc5fe8aad036e15643e3446f88de2ab4187828318d2))) (q (q (ReplayFast.packedGroup 6 0x4d4c0968e3b03063c3c747856f033500b60168901005a03cc48286d511e21c44079802d120a1b5402c888d105a22dc0d988ed068e221c7db8a510d761bf4398821a85db0cf416941b381e600b448286d50366016445b82ed111e22343d4882d069e1cc4354869f11f209ec346889d11e6083c13f9353070623ba176c02d01e61c4448241b381e600b44828901036623ec3268059116e01b403580110e6202fc0cd834b1d8e36ac1a78fcf11da0b060be87d080b300b448080f3005a24142f881b311f6193433f88b700da01bc2fa830d11fa1cdc48981d507260d2c85e82c1111e223444386f70df61ea43ff87f91f6e016447687d114a21b041bf873111e623e48d181e711dd0166036801300b10b0601688b7069606cc47d80f3157e241213dc037007642ea02cc34f20be0abc02c82f4836700ec01e86ea805b00ec01e81b30dd601bc036830d05da00b40d982c1002a078c47089790c9a0d9c13d891a86cf0d3c84f42c191c219fc03885b50df217ac4bc90bd111e221c3ce8fb7210a4ca4459891b0cbe3f941a7905f055e114c27082f4836701bc036830d05da00b44708037007617c40d98979215642f445988870cbe3edc994891b043e1aa412d41b391c21b8400a803b007a01bc32c86f90bb6078c36482f3068a0d3c052891a805b1b8434482ff06ce193485e888f111a224c84e87bb105a1f741d585f10dfe1b948a485bf0e061aec0d983bb058204e439886a706aa0d6c036806b005a004405f819b1b364354020826d0f610eae39882ff06ce01b4035819b1cf50d9e01d803d06ce1bac17f873111a601b4035819b06963a7c1aa87d51f2e4ca41a7890c86cf1cc417f85f10dc20d9c46386e105fe1a24036806b006e004401e80bf03360d2c7508d550dc6366c35380bb08a23a8a1b3c21b0bee467a176c06f00da0c34079806b00e2263c17f89510e62066c288821b1d4903ce07985870e1601b40358037007601bc038872d05c2186414c830d04ae0bb445986f5112e227445782ff050e17f477c42ed8b0e1cb407982e1007601ac037829908fe0bb44bc808112010bb6079806f00e2161c396861900d60a64170847f1e1201b4186937b0d6d03ce397806d00d601c40798339033a1c7c28890a30cc2231c450827f1d2d09e623f8287112d03ce07987810e5e01b4038871d0e3e144432a82ed04f20d9c405427980de01b4186801503c61ba4035872d05321cbc2c38037002600ec09682f905ee0d14394829d0d9e14c4299863f02a2096c18987c9105a09e446988d10756238213cc72f0b0e09e424983ab11f6237c4bb43ab8dae1d24361868d0a16250a13cc979120209e445942ed8e3e1cbc03680710a221e0432a872d00d600dc01e82ed093a108c28e42ed80d601bc39682990e3e1c7407987810e5e00dc0088017007601c434380bf0676096c31f8413093e117422f8577075503ce3c0872f0b0e01b403580370022005c01d806f00e21a0c396871d0e3e1c6414c91170a22195417683a7017e164419d825b082616b4079890112ca24a4912894e81e71cb407945918e5e01ac03886e90aea0fbc24f845e85db1cbc03680710a22195403785870e5a186439b91170d0601ac01b803d074a1274211851d13720bb4937451d8e5a14743c180f381e623c44a586130b211e0e07988c68d871a3449045ad8e5e161c46988d111c222dc45c88cb119a22f42d686d7053e1b0a28ec72f11c2246c152893d0a3a25923c0c06f00da0c3438c806d002a01bc157834f05ea0bcc82981e31f4a4c6c4f4477f855e0bea3b7c039006e390a379c2150422225a361c6f30d851d7e08984f51c351d6e74687578e3e3a5a3a8c2ff0e973a7438f8ea6873b0e746ea8dd70862374a02bc05d00ad1d262fe85f512fd16be2d685af12fa1be44c0473d80ba3ec232ac06f00da0c3401c803d123623b432a890889b70a9c26d43b7807600f49ed425f8cd6191c01b803b007a095c12f827d084a11941db901a8e2b01ac01b803b00de19ac10f829904b5018603080130022005c4e746f98cb21be226dc4db052d1be601d803d15151bd645a858711551bb601d803d0cc6176a375c6590bb11ba63338037007a0fa429e84288d6f23ec2fe88fe8d57010c87c46299bee35740b68e5286f31cf431483788d4305f40ba8e328d2f36a40bc8d888d17154c75b466d9c96478c7144661807200f433044759bf211d472a46619d924e8c6fc465585fe4bfa315c33f05c1184e17e82ff11e20a9c14b46018c9a195445545f7a2161c0a2f9c21b1549167602e82a72659161e37486608a9f044c6f342e180ba0a9c17044ffa3ea135602e933e847708ec89644338a961c542a2439d873a3d942198f60873b10dc21a8f5e83eb00dc2dc85b70dd507c62da85b7073907961ea854e839f07940fa81f703e233f431e85b30c5e16e467581cf1a61022e04582eb25b511de02586b6884f0efc23b881909fd022e023804519ed021633680850b3a022a07cc6ad0e6503de26a8c470bf217d462440d78e3e1cca045c66d01f2021464f85a3084d021607c866d0b6616dc649937125c2339c2f98ccf03e200cc024803d19be0f0430092bd19c2035c66985f701a202143c486a1196e03dc81b808b0b0e0bac668868b1dc102163018cc30eae338c2d985b725d20e3c64383f7010a3f4a06bccdf0c26) (ReplayFast.packedGroup 6 0xc4c7802d11ce0d1c00b807100c225f436b892d0c9e16bc4b982a7052e0bf410a87d70faa1f4c4168f970ca23ba4188894113021aec37f87010be213cc8d1895a80e303cc399401781e6005c398898c80b3428c13e80f311ce000c170833319fe2472016c0f3000601740368013002200ec01e806f00e21bb44be8017131a19fc39882e1005a1aa435690a3047218541998fd9200624744b4816902ae393472085bd1cb100b6079800300ba1bb400b898d0e6200b44be803b007a01649608e791d2216f474d405981e6000c02e86ed002e263439889730cba239c01b803d0f3e25044be803b0d4e10941ec863f07d2096c4b488b50e0e075c41383eb12a100b601b803d01e6000c00b898d0f3e00ec13e88e704fe22d410c865d04b618fc212848d258203cc4a0801100d603044738039006e004c0b087de802f03cc3448262800703cc0358011007601bc0168059033603040018299002e17c404088e7131a250449683b704be0a1c4be88b5036a02ec6d64081805a000c079808106ba247a040c0170be200b41db825f010222bc45585fd1165020600b85f1076e00b404088db11a617f44704081802e17c41db805901020a04107819b042e223c7fb87a9070624d2040c25f002e17c41db806b00de00b414c805901e600ec4bb847f0686020200bc02d01e6005c1ae894a802f005c016805901e606f4131c35d12a1097e035806f005a0a64079871505d906f652a8216802f00b4001819b00b203cc47388db118622f4370867324f6225c38a833d04bd000e0cd8003118600b449c867501e625043298059042e0a1c44788310d2a11c44998001125d000e00b802d11b619cc02c80f311ce1b8423480030892225a001c02d002e236c234867301e6239c32983db00d601c40cd83f70932016400a803b00de06f42a68263075e223c3ff883108721a441c985f10006244c0f188d70bbe3b7a131c03d00b200ec77280391c260aec1318f2c837b00b400b88db08d201ac038819b07ee126402c806d007200ec01e806f037a3b9470982bb061a3cb20dec265037a27a4016801711b611a433980f311ce194c035807103360fdc24c80110182016401d83af111e20c434885f100061cdc6d782f1030638da001c03b007a17c42de800284cb00b400b88db08d20164035807103360fdc24c806d007200ec0378e191dce0aec1868f32837b00b400b88db08d219cc46b80f311ce11bc4704017837a195c107826507b6016401680f3002e11a44c687050e1e223c449936d0fba25fc4f48345036e0bfc23f8352802f01ac016806f002e0a54038819b07ee126400880c100b200dc139827b045a099c69f42738cae083c035802d00de005c14a867b07b601c40cd83f7093201640798039007634147028ee31a060af47c587c110be223c34a9019131909962a68273017609920dec017005a03cc45781bd116909ce02c802d01e611a4233898d12d61b841694267807200dc01d8d471aca35bc15d826d04d609ca132c06b005a01bc00b82950cf60f6c038819b07ee126400880c100b203cc01c8037007600f46ea8d3f1b5e361c6dd843d07fe08b415e87fd231622d200bc059005a03cc133898d0dc20994233896b051a0d1405d801705a715b42b489570ab6258200bc06b00e200b40cd83f7093200440608037002e00f44f483a9073a0ff46a084311a790a36133802d04ca03cc4c6865300b23fd448a80bb002201ac0cd80c1005a01bc1468299002201ac0cd80c100da00e401b82d3063e064c6c2428d806e00f46e483fd1a75099601680f304ce263432980590dc21c1433d806b00e2066c1fb84990022030403780bb193643944478887051a194414c89151b760d3c1328dca84f700b4035807103360fdc24c8011018200ec13d426780d601c4016819b07ee126400880c1007611a4133827b817636ba133c02d04ce01ac01c806f05320a1c702426780b200b4035806f0576098c14c82871de5098e036806f061906f632480590e0a1b8480c84690c9219ec1ed806b00e200b40cd83f7093200440608059002a01bc44788870ffe20c434a86910be206f421d8c9b07261dac489826303c636ca0dec4690c9200e401d826d04ce09ac3b58cf91a2e32ac67782e7057634320cdc27b11c2066c14381bc84f701640de819b04fa00b4079806d00de0a1c13c82ff061a239c10b88930fba09ec40188b884f701b4035806f00e209ec0c986650c3239ec46941bd8336016401680f3131a06dc1d5847f05fe22bc20989150e2a24940de8f888827016401680f3131a1b8405288da875700b41a588da86ff0604712419b805a03cc1bf898d11ce01ac03782990d0e01640368037002200f405f834b033615bc424830d131e24b417f86491de235a41fe82ee833703cc473834b002201ac05f802d00de0a6402c806d007200ec0cd8ded1d1e36647e58e7903060aec71282e91d150dfe02c802d0d0e03cc1bf81b711b60bfc3f589150e6615bc82f437f80b200b4079821711261f741bf88e105fe0d4c399834511d50dfe02c8217110e3edc99493d700b200b407982ff123606ce1a788eb0e65016602c800111e1016602c801100d602fc01688ff116e0a1c037829900da004c0cd8d991f9605f4722834f02c1016645b834b002201ac05f802d11fe0a1c037829900da004c6dc80bb11de)) (q (ReplayFast.packedGroup 6 0xb8e17190530da118ae023862a8d431a2400e846d14191a7e1c0845889a31a242da860f09a1032e06580d1019a356a34cc3250da11a5e0bc8e2c8d2336ac71a81811d8d0f8e31983e28ce305dc724466d9d2e1a3c76d46018cda18046c881811c3d0c6e18d86d085773a7415d8e7c8197354c0678e928193032406780cb1a7103266ad80c91b45198e100820702d1015626380548cc3366471281831d31195e32386d52055195614482871335194685e86dd241d193e14389a48c870a1c4ca462b80823632098c139026238ba30ec289050e226a304c5b90c5e1b3430481688c330a9c17946158c5e18ec2124613836e11c42368b8a8c0319b40bd81771b1117de2fb86a10d2d17de6c88e1f0306395a2aec289132d145e253855d0a2d177e2d986650c811756383847107ba1a5442f88230d7a3e2a14dc20104860a6a02ac3c303ee1bec02a45bf803e02fa22ac0d52632115497745bd8836101a2d7d229250916b602e914085171b641454591804a007c11345219b0639dc0b68e1c8a3b012c02682f88a3701340ff807e891319d4339867114c91216244848500fd12960aa89c088033a7c73f82bb1be5059e34092a281df03bc28e8a0a81df267c077872d14260a1c149857b032e1d6a077c16701de267c2bd86b881df03bc4e2834f133e03bc4e2834b142e15ec0cb8cd91d5a0d0c4f7805d05521b7c3c8883516024cb44fc41678a4203be0778347133d03be50a80ef094a280a077c16713f2155c0774167942a22b44cf82150a36285c36a8711014a221c4d88fb702ce100228dc99f0e5a12d4509851b13ad03be50a89f9101220d441f907f0fba475450b872d142603bc4cf45878fda05a22adc7f70e2514861a789c48a3b00044f7440987e6102228dc64908e20bba252c51b094a27ba28dc55322f615ec806883324a6086c4f7450b83be017403c8203267e09ea14bc6d70fd220b42e086ff03620bf414b420b80f6453a102c205041605a20e6c2c703990b1610e82c486034cd418044ffa6a604b227ec28904fe295a26dc2a7052d1306360831288f342fc90a87da87ab1ad480d42c385863952145c4f5051509d60fc8274802b4e543e7801511261acc38843b38d0a001482c83a5234607840ff8123076e0fc48c0846307aa036404a887b0d32198c1d94123a34641640ff81e1074a1a14002812309c627dc0958143070211e423144b991261f74077436d87ce0db224cc0b10166007c8d24493811a0582241c07b253511fe20c816888ef04d409c8de48007000c23b4479800612e2237c0030981100600184008813000c2044469800611e222ec0032435115e001874e8247000c091445380061dda228c0031451112600189e2887b000c82244118006104221dc0030ba90ab600182ac856f000c15b4439800613f220ac00310e9104e001928c87ff000c94143f9800648aa1f5c00324090f6e00191b8876f000c86743af800640fa1d5c0030a410e9e00190d0873b000c8664391800640f21c1c0031efd0e06001905c86e7000c8234199800606621a9c0031fbd0c460018fd08057000c015407f800601fa176cd711e2a0ff4788425d84ba088410f816085cb0c7c19e42e18d06078a139c6df13a900ce019827284db017413642dd8e0a0fe20d1c03303450b6e322839085b30d1c58c40d380ba034a073c0d901cd0b5e2b9921685a715d420a42bd85661e32150c05d22990a7e02e9138852f017416b428d80ba0b7213dc05d05b109e602e86ee80a3017402840ef869a03ba139c29f054109b615392f884d718dc4b642698dae1e82133d2cb1fc1099610d8a32814b1b8405242638cb21cd212fc6db0f7908e61c08e968433017492a421786ca4dc20ebd07f1f2e0a7c1b99176837b0cdc16641b585f60bcc081916683371b9c8f8416b867e0d0c190816980ba0b6a079c14126360b92060cf8108ae1f8a040c003200e41ea038c5bd096e2b9a037c08d0a46058a036c07700ea185a035c2f9233a0bd2030c6d50dbe305202cc14909fd00f633988310ffe11a4436403b84da09ac77640399b7a36d41348dce806f008c0b5402d8cd60884053825a802f02349b18406802b1f343e788291126146c30e87128027000c0259098802315bc1d34003802e005400182a7052e0bf4470802d00222afc4694011802e00b400880151172000c01d803d1faa21c43218659006e1bcc0099326805b004400a8349117100561a5802d002200f40018015113e21c44868017217a224c3ee84da805b000c1a382a7052e0bf41aa90a1060d00561148011000603cc31540138006221c4498fb70fba0c441a9829d05fa0a5a008c00300d601b402e803900763ec40c980150666428c009801100590056001805d007200ec7d88333006e1cc400a88d104fe22a200ac34f0006017401c803b1f620ccc01b867f0e561534154801700da004c00a806f00b204b417d81e30df2180400182a9052e0bf400b87131122224c3a087dd06aa0d2c470880911950166008806b017e000c02e834f0e624b0433f872b055203cc03680130ae6058c19886330c7a18fc02d8483210100de23f8279115d00b6669876f2272058c2938e96802f03cc016892d0006005c02e803900763ec419988b50146239c13f805900da01ac01b81931aa5005e079891d01e6239c00182a7052e0d1c17e835501e6) (q (ReplayFast.packedGroup 6 0xb7a26cc17b1ca9116e886845a81cf039c01184d88c37186c2e9477f82f205fc714476589e613bc5cd47359d5a1cd474e470f8e1e3b0a086c0df0eca44b408647779cae05dc719476987d20fbc24a475b81be101a3a7c077152d1a7634e929e845b08b473e448b9daa3b642be8ed080ff1244245807e8e0b087401546f7837e077a36cc69b02190ec634d83b0812335ac05887650122117a34bcdfb1ac205b472b423984723a9a214c65d0c7e08941f1842909221e1a0a7c2af05ea053c9048c4f06a61dfa1d8c6a30c8106060bd81811c450d3604283bd07623492052c34d014919b63708ae48ca3197442d44bf868e294221dc02110fd050e0a186890b321d84288440b82fa367a1e2c2a5001a2e4a0d6c1ad00550e7e29c83f508750c6e42e85448287050c344874e805b00b40b041db81fe47920a1c31b0c76076c18d8689032e16cc0a193530789050e18d81970e52452c31a863b08160e7c28881430cdd102e34485b3078b12fc268431b878a1a2425487770ee60c6c3ba43d388220bd21e2c19707a601641e2840b02ca19b43b4814f02861b0a205c66d08ea1da490a840a878b016499e86890e4e1ddc399871d0dee19b423a83c5109516fe382875b0d1e1a5a205c1430c010f1699a9369078a3f1c20585da87a71a2425f83d30a22050c99e81970eee1ccc9a985770d0e1c7437b887b0bed06d636781b484671934328420381b616fa0fcc6810465073610181cc834f07e40d3446f809211ba1d7c67515550c9619283ae8be71b642f943798aa60de21bfce8f06fe36623c5d18702c90f1699a83c48f133854736816d1af91e0e18f85a48f0318ec31a845e8eef1c6439943c5878a1e1a3b7cf771b060ff47b646e58dca3aa23adcedd1d321a3c76947059c8a39643478e508dd70a1c14489988cdf395471881791db116fe96f91ca886f10dc7b745a5867e0cf412781688b1f149c02b4437886e376a2c2ce510dd637d21ebd0a924050f3e15b828c878f0fa48b043c58cd6090432043618b0a324a137c62d103d052605991f682330a1c1cb403b9c8a36640ba8e24807300ec01c826f1e1903f6196833e81f7385c6bf816d1cdd021e0438149079e0f5c3828687010e052408f811900ba009c07e80fb1f922c1422c863b00b1021e04385a50a0d021e043859b0a0d021e043870507ae1dbc1b0809302ca05840838af686c31a1c951816484cf417c0b2408784ce1694043871507ae1c141b090c1078a418490a875a878b0f5c38286870d12099c2d283d3010e1c5424f83c70cde417c1e2871506c243043ad42678e2a1c141eb8267028604b42df89cc84cf0d8438283d70d0e021c2c7859b0b4e1dbc3bb8849242a099a3bbc5f723be1d6a3b7c3d70e0a41821e2d12d07891c3e71881811b4d1c161eb856f0b1f1a241b087328a131fec38943cf87a6169428443618e5e141a133c423204a0f941e7826706c211621ebc3d70b1e4cbc9bc85070e5e169c2cd8087067e3ad21ebc76f0e2a1c1487a83d68e0b021c28386890e5e169c2cd858f0e1e1ddc4f443d78b1e141c2cd876f0d224d3448983d68d23448482043d78ede021c28383d70e5e169c2cd858f0f02405c153805d0eee1a24395869105f618b438281a724b11e06397806b0eef1c1c75a476f8e2a030c28385a70b1e17da057c08d015d1dae36584328eb70cfc8fb474f8b36035a3a4d05f067d1d06317863b08411cd61a88e8c8e0f0c7c19f426f84de3baa381c5230a8d1ba6153827a8d671a3c746462b9c6a3b740bc8e58810f021c28385a70b363ad2043c689010e16d438780870b6a16cc31585a70e0a339a315c689010e4b0c399458f8b1e141a043c5070b1e1cbc38a80870d66090412a84070dd24cbc31546e98e4e0b9402e87028c57021c359850707ae163c4f4862b202e21e419984928c57141c2c789e907ae01aa286c0430c551186186836687af01f43834111855605a2043c5070b1e169c34486b30482095404383d70e1e14340a181111fc61d02088c689010e1c3c35982550d064cd438a80ac810f141c39786b308c21cd4120872f04f2163c2d3859b010e1c9c374841d02221d0690f85f6810f163c2d385a50b3623ac395921f0c6e021c1e7850d028617da39ac2550482093c8ba915d0bb20cf4364841d0e4e1792230c6b304aa093c28387150b4e166c23080ad0bb24cd434187051db51c5603b80730a1911861e783890a1a008c230470f87ae185c383c0790a191c1600087428d67141c2cd85a70b4a1a24383862d0c721a0c382825b0d6619b2383c50700b21cbc3448707067a1c3c1eb93670a1a01e48d081cb0dcd1c3e28385a70b4a166c34487050cd91c1e283858f20bd1c163b085990a191c0e395864107d21bda0d3c1a705c1092e12590b48cdb19b4768458d8b1a3282380c2e702d11bf67188ec302ee395201dc03b0071021e05380a9010d1be682f833c8def06e418f87b48deb21e424946f3810e02b2377c0572411186e316861a8ddb37f46b1816d1cb1094611e82508dd705b46ad46e982864d42373c2a702d1020615880808dcb3a641a88ec48c9f0a24327447188e22b42361c34f23b1094e1448287132108fe129823e8d7b184c152469591ea1a5215dc2bb1be11ae61a58e8e880310047418187214e365a35bc24305251ace1eb90868d5b00c401a802f1a89) (ReplayFast.packedGroup 6 0x4b0c38f81050e520cc2082c08506de460c991874081531ca402d80d7003a1b342f2874500df16d42dc833a80b70074037832b0152007419b80d70e321c7439293350f0e01cc90482af00b61b0a054c01d072201be06b80a9020a01bc38b81b8820b035c0548197003a3ad419b91830cce0902054c7330152035c046801d0e5219fc082813300e6482411d86c2820b197c7f2913b020a026a054c73301ae0d0c1ed80a904aa2b1400e83210646023429b814f07a619fc35789172222200c04d83e7111240141db86d101fe09e4273867d0c1a0ea20a7c01d063e4ccc0a743db81ae101c0399209003a0c7c190808d04760bd21e9c6d90eb508ee07f91b10ae6058a08bc6cd0c7a49da06bc0d71f721ca400e81170d85035e1e9823b032e47dc06b847487a708ec00e872d07231ca43e14301855e1e6c39085e4847700740cb823b0c7a338c18080d7062d0c060cb823b19ae0c040cb92d504750c0600e81970476338c2918889010a0dbc36686c50e061e7c2bc83010e520f6a180c01d032e08ec67187030c2a18f431785b50b721b141a180f904b634c43c68366847708ec29183010e2e1c6c3928a5286771efc17a4301859e08ee0cb8eb5003a08ec38e82418e321c940dc809b122d08ee11d87328137026c296816284771cb400e831f06420c8c0cb83430cbe19fc48b85a10a5a22248028163072203fc368823b0b761c3a11dd0050cbe065c12d80510ba6113c38740819eb63d5c37d8f2a803b065c00e833b19ae007419d819704820c041e986671d6a1ca43929335047602043c343d38602090400e833b032e3ad438d87250eb10c06399801d04820cec0cb8eb50a8a152c33f8fd9047644b490487290e69090600e833b032e20848fb8fb90e52037e75686711c4d00760cb801d19ae0c0406f801d032e0f4c75a41ad8042006400f822108a1037e00e819719ae007441081971d6a47dc1808669242a1c5c39687290e4a037c34d93351d623a34120841b081a488c11f895f07da1af4300922903591af60cb86010f1e4d443da8e630d1e3ae21f6c3010cd2007441081971d6a47dc39487250d3621bc39a4241832e20848fb8eb50d360902180c01d032e3ad4180854487a71c5c7ff43019042065c1808fb90e5215d439f86008603208400e8197102a485439481971b3a3ab40bd8e4884834da4040d2090e69007619e92c30e323ffc1e9833d0e321c7c33492c31042065c23a8241242a1ca4392872d26a60c0476883ed0096137c07986d11d4e020400e43ed832e18021e9c33d0e324b0c7ff833d258619a4392819710421c7c23a93350bd21ca435e87190af2200c1f6807324124d441e946bd867a1c6438f92c31042065c40c87730e4a15d47ff84750ed2200c76880a92412007475345db80da183c05685db00464eca06fc41701bd007600e86bc9043208419d8a1d110120860cb8821143a3ad2410c33d258619a438c881f8e4a1ee240cc72d0679205625e91f681bf037c40a844d26d1205620b84948f6b06dc8de87b48e7f031439f80c28ed31da42f4810c9023105c95c480f896e4caa0a1c143010d201e7f383a8900b15146714101825a0094080925c900709542f483c726d11ff61d38330803b0bfc00e47e5843e44b21b0c36119a51a6e06e823b26d113860d587e48603037c180436d8d3604320d6c04b09be13841b681ad0da113ee75984fb1d6d1fee968823e8ff315f431447f79d2a15f474c47f19d661f3637d8e9c80e30aec6f880711cf9193e31d87a28bd3090412a86408a37193c0db43eb89d2013c1f544379e72371421a8f3e886335dc3e68e64878710dc21884351bb10f062be8e94826304c428d81351bc10ef61e083c31eea0ef47b14235846a17a403643c1877e0ee41e08f6a87870eec1e18f66876716d41d947ef9be204e475947ed808a01046d847eb9bc638840b68d4a845b355c1168e8c83e307c430a47e78bf217f454f4127823e04748fa812689f715f4758425384a613ea00ec01d0d4315ec3508ace8477037411d92228f9b05b47074147893a1f7a08bd2091f72051c08b87cc8fbf1a543edc46509161c7c75b857d1d651a56768871f1d6113be0b68e1a864f1a542c1419b833613bc19347b1929a25243d8418189de06023e8c3511eb11f3617d82f5189e0d4a3e4c4fd13b11f1e13f89fc8f8b11d418f8ec281231a046b590bf01211a7e242869e8f7b033c02f4037806e493208cc215068e0462244c48914ba2f2c3de8bce86c74ed4438802300520d8c0cc41f98f3e37ac0fc44c1898248823e1c2af0bc91f06414889123691efe56f82fa807b192401e47bd850e195e2fc86568f6b003460e466d8dbe19b2299c4330a650aae23a871f23ed06fe19e833f055606fc0b447b38a7a41223d6cdef1aaa05b472347ab9db21c7c75b47a38c6218dc1f493688eff39240bc8e268eef1ddc76241858efe392c0c28e1e8f432adc0ad8aec8ecb36740be8e488a3b2f1427a8bdc87a714741e9465b8fc6196c33482928a3704c46fb4235879608d428d4615810a0dbc30a4031806200bc6a14181979e13cc5e241778eca2e3c27a8ba682eb05dc6e78e3f02ea39aa0bbc1811b2a05dc6c74795998605ec64947938f2613d42778af28f272b842798aea8f23394c76081771c5d1e3e3c78ec0879b0f34407478f9ca605ec6d2478da0aa))))) (q (q (q (ReplayFast.packedGroup 6 0xd40fb80ab0b7216d4068808300863144152871f256e07ac00684d30c761b2c12485450a72180c28180c9027a130c03e40ab8b9e011e0748046810700d406880430d96141c98083c9083213aa023ccd70e3e03a466b8035008e16cc0f6808305a24022041c63501a2011c317863d04b61d22023c043006a1b2c06892b5086500d60748cd7006a020c02180d1008e1c7c06e863501561c1c39540dd810a0dbc31a863b0d9616d42f181e50412314430a83cb054a003460d83c509c611642788c05072a2f22041c043006a4b0c07c92c3008e010c167404799ae00d406e85b30b7236dc36682490e3e0d0c7058168806b335c38f804301a21b2c41d80350e0e10ca01ac117021a04d411481c503561c7c317863500861ccc35781090a960fdc328849100fe43d40f8812f069a011c15a8085006a339c0e787470eaa321c0418c928357010c38f80d10ed504d638f862f0c6a043402180d10e661abc084863d04b61b2c19f883b063e10ca086ccd70e3e4b5c02182cf021a16cc2dc8238821b4b5c366810d02d2045a086c0d1010a0dbc2d985b50d8a3fb499c83cb0219045e068871f0c6a1be2084c043044d03f638f80f8815702141b7863d0d9a0d0c07e866301561822068c0d101d3010c0cb40d199ae000c021c59f0b36010a055c2070d961b3436282e923f60e72022c5b30b6a1d0c02240438b4617842d1804319ad01162d985b51615010e0228419008501f61128283010a00d403e80ab0e9a3382055c0850b66010464e8c9712f6325203ec085006a34cc65080410e99010e2c58045008601f47ed850300fa185431e862f0a924b8c0dd82d10a8101f630a86cb0d9a1b142804045808618542c5863b0d96152429c81bb008a11bc31a86cd067e0cf403e84d3063a05a203ec229019218d431e862f04b60b1c04586af0e560bc40f5836100f9022e2d985b50e62183a022c08b0b760112045c63d0c5e0cfc19e825b038a0b1c10b407d99e60a0c2d984d104aa1ec466940458d961394042836f0b6a16dc3c083ad1949010e2c5808b256a010c05584190bed010e20c82fb0bce162c07485f7243e0fdc36584e5008a073406882830af6021401a86350d9a16d4362842d21e20da403e9053008607d2074c6cb0d9a1b1420281348117162c31e86cd0116134c5628249068603f408482e902d1022e04580e90d9a1d1408b85a481d3022c36680e90f060bd2074c58b0211022e0688cf30b1615ec2dc81ab06420c64074808b0a7618d48a5872a81171d141418085006a18d436585b50b6e1b149a4840723061e0403b807507520f84171808b0996174c67486ab17ee32f425b874c8643162c0848635063b0ba439541f580be337a084c6cd0d9604240fa85f683ef081c23d41ed859207b20f5c31d03ee07ac67a431d9a2207a467d42fb8b6616e412782d103a50b3e042836f0c7618bc51f42b599a6033464341ed8c7a18bc69886d281a3337c0688cd2839b07341fd81ed19d908961128ce0808f011c0208c98850702141dc83bb1a4d0956042836f0bfd09069e281648473093c18e42278d7e4b0c33b42258276335210bd053243907361fd8cfc837718ec2dc85b702be10e209ac49925861522022cce1026a32da021c045008632e20d5c24f03990436042836f1949035e0348063093d01be07f849280b7000c75a801d0e5a035a001c19700b6000c96a87328007016c96a806f00b618f4366801d021a134c0018249158a03f4174847e8007016c08684d300de02141b7863b0c7a18bc00e8ce30376000c07c84250e06151c04e81ab1f0106ee671804b0d9a42dc0dd866302d21c0c0a0807e835715c409e410d80de016c0868745100a1ca42ba921f0f2a3362086c05b0c7a00740d5810d0e5203f20d5c1ab00b506ee042836f0c7618bc2128703216d06ae1678ce280df016c39486cd00dd05d6034806707c1043631e862f04b60b4485b405b832e016a082c7e10bae0e2a02dc05b0092041400e8729021a1c7c19f829f07fe1512086c01d0482041402d8d6b08ea0b2439481750e5a04320bac0fd0c66030411c405b803a0a9c3948241003a016c02e86d109be1802086c71f00ba06ac155405b8482041400e810d066a1ca414f805b053e0cd419682250c660ad4399867f03760db434e87590fca1abc2148063042e112408181748377017423a82c904aa4cfa086c105067e1c7c00e805d0e521cb408681ab85924cfc3088238821b041419f87290e4a1c7438f8241003a017423a810d0eb24cd43c383c700c601cc210864126a206ac2bc8283056e1b442598025044d06ae0dd82b7044e06ac17d4255852208e2120c01d06420954024809304820cd41e98573200a0eda120c3210482007212ac01d07220c84082801d067e1c1c16782550e1d0f4e082801d00ba461c19f4321803a0c841c8c3350e3a007402e881e8643041419f801d053e14ac8e1425589be0a7a120c59d02c908ee15385870c31044627b8111044d04160cb81048303060428e414f9b0213bc7394105820a007419c80d6820b0074394810505924bc2082c01d06721ccc33f865f00ba0ccc3dc814f0e52485408280f30c01053e00e833900ba1ccc33f865f06661ee423a82c90e524bc2082c2a70b49035e02b805b8a3e151200ec05b0c7a1b3400e80d70e520ca206bc05b0c7a1b3406b801d0152) (ReplayFast.packedGroup 6 0x15a4004804d0c0e008c1c4807726f2009c02a806d0cca0cf48fb93690e4e02b202ac33f0291009e2a4856900460e2403d800709aa009a026c5490ad200249aa857b0a52149c57f80c300d64f0c1c4807700f60f4420390f500e20324098850d009a01b419e8c4f1d6e3ae474e8eb300620154713406b800e00242a485690e6214a429393551016022c48980b3279e417c157805710e60c8c1a1862d034e032c12d85bd00ea01cc377810100d5032e2cc908d00e21b0a059c72701660eac2e882788187001c02b80268167001c34c406d80da4f0c9da838e80db0d8c3034023804600a41f98198804f047408f802700d901c607f9267025901b603d838880131cc4004400b8de20c0c2fd86fe8013002c00481b70a92162c03e835d1732194c038806c80fb0d74619406d80022d0425d8a768013001c004854900da149c02b92e280db002c004858b000e1064074807909aa047a004c009001601b42c5807d000e27a42a4859d054e015c39580710962149c0da8f7b0c5a02b404780d305aa0cfc90a84e103c501f61de85490e4e001c15c81b700ae0d3c292852700fa1a5c8fb86290dda003c19f86fb02a608a412582510f5a032c17482e7026235440d18e4080fb0a9c9a485f705d21694374406d8a92162c036807d036e3dec038833d23ee3ae4293910101661fc422591b280e303dc16b812900e101f600385492692023c293840700ea01cc37789e900d61bd4038810080db152400381b7069e0cf403691f71d72149c3f882e90dde02aa036d34923663acc75c82e90f99013619f91b28013002c2c5857b000e152402684c305ae167440580d1025604a4038833d00de05843f78eb900da024c3b0908d0192037474e87f105e20022038c0070b3a4f3c3cd905f068609e407a81c7034e1182026c54901ee013419f829300db3ac43598eb8809b001c2a480f7009a1cac316863900da149c21d8057067a4d840d388730d920acc954849304020972036c72b0c6e3dec29c86cf036a069c056833d02d20bac036404d800e152407b8727009a149c2948057067a3acc7578eb11d721a3c7468599046e423407a8070809b001c03e833d00ae149412585e9009901f675c8eb123ee030c347807d1d1903de9bc93cf055e417c1a780830c5a21cc13c81a70bb103a631585f7196a16fc9c740d1800e12a429c839f0c6218fc31b83f307ea030c19e8343060204ac178802b035e093c35b804d8b0a013437640c3800e47dc7588eb90d361aca036c62b0bee48547c08585009b1a3c721400b809a162c2a480c300da1a1c1f78aff08be08d40688af5000e1064156800b05ed03462c5905e80db001c2a4858b0186163c003805d08324cfc039806c8187106408f811d25c601cc012801f096206647cd90cb0bed02c60c2877680db030c2fb404d8a920134254856510160b5c1e5806d279e037439380b1000e12a429c83f507e618fc7ce82bd073e11a4933802b01a217341e58a9d075103764f4847326a6091a036c0070a9216742a4856506860cf4036937881a309e44dc860e8167139409581611d6e3ab404981871b3902b68fb9349011f023c056817f030e3642056c08f1cae05ec6d4408f9d8a102c725404d8b16152404780ad000e01741538057051a149429391f7009a1c9c0d381b4809b001c026823f06ed02b6047808b0b16152419f88710c1e1d3c731868313d2001c1538057040a149418882510e0217ba047c08b0b16152404785270a52001c21d833d015a02cc4f4872b0c1e155431682f305f21b24241935081674f0c19e8727016246cc049910108222bfc11a82f68163001c9a780ff04f217143cc40ada412112c055d10d2365023e045833d23ee4d242c5808f016202cc00f80730159023e2a4833d23ee023c05586c70d9e1494068862d0d061c9c2ed827505e5034619e91f7015612c436393490ff6451c73180ad825a17da055c0070a7218c431f83f307ea1e8c98484110e9e1734368408f800e48249a28c4f016602b43d18e63220a1994047810a8117162c2a4808b000e163c9bc408b8b164f3c2c5854901160d0a036c21f063e057c4f4860f00da199405680830b9a4d7412d408ba0be0abc1a793790c5a1a0c439815f00da07fc2aa80ad05321382042c007269d00263568eaf1d663a143f681e90011020e0038527230d01f6126935a809b001c3ac93351fca01347fc93af03310136003823f0eb1011610f8428806b19d401a40438c92175201ac3472029001e00381970089001e0228007010a0dbc31d862f0b6a16dc0458d3700fa00d43a0908b0b2a12344038042806b02140228007006a323c0268083000e0114973808506de16cc68a85e705a2343c2668bba809b001c6978045010a32c425b804d01070ff42d48d28806b01141018731006901f62d38044809b16cc2da92e4808b001c6714043800e34d42da85b30c1e34dc69786cb09c6348426280f6806b16d42d9860f000e02146978d37196212dc02240078086013401a8063000e4242026c035008601f40ba804f009a012c36585b502b20e84265920b12a901f6021800319ad011e29188888087167c31a8035009218ec027858b08c61b2c0ac8175009616cc2da859b099625644a98955126217d42c64035808e00d402192fd19ae011c01a804325fa011c02180fd01a218d438f8749008e)) (q (ReplayFast.packedGroup 6 0x64024804b00ce01a41048225032a0954023849d089a111406b82d30116058c14a82490075011e0328063044a06540ce80490096019c0238295049e09241bf404784121ca412a821f00ca018c11281950412006c00c8049009618049c4809b008e046c12686f3194e1c9409a4047808e082212ac01b003205840328063044a0654024804b0c02093e3948208849b006c00c847504aa0582112c22504120124025824d049d0956024804b08ea3ad418f870e84130824025801900360194031804902c2064c2fb4251863e3672127c58b210106760328063033a1cc40ca805a833b1cc40328063033a012402585f7049b006c00c820902c1092e33f806c84931874458827f11b908261a782af212d07fe3398a2a839b15448084123878610ba002d1a320b207fc342800523d6048c1d984ad0a0a1a7a094d1a320b207fc1048129090a0732123c60b0e6d09163e38a8484571ce443842058f5209c205ac2870c8e1c2433a8215068e08ac80c86b10d6a081425f80b50f9620c442288d507b240b2115c2150cea1c2444788870f5220c47db839711aa172405a846518a908a602e82b700a9083e8369232831b19fc080418b8f8208aa021c18d03162b04021849b13690636587818d0e6206dc0358a2e831b062c5608733024300749454043808606dc396818c8087048441387a9008504860908afd048a0a945848aea808728bc140812115fa0914152820f0cea154c0218ad10c9608a41a58785072e2b7419380b50d0e0f94232845f0aee1ca4043879316350916397818d961e46b4517418b83162c3c0908afd0e5a06dc3fa87d30b6228ba0c5c12115fa0634152815b0aa63f040c58378831b048457e8731036e191c2ad418b905222444354121831604844438aeb031a467c587418d848a0a94575818b024220cc5808af30b061cb425a8471036d062e12282a515d6100c48185590aae2b7457983ef1f421a1c7ce9353021601b41d58345041a2b040b0827301ba1c5c58741218efa091400e8121161e05460cb87aa82430914575870b02422c7441a4121854a00745758b010b022bcc27684a910ba13940a88121031a062c1a290d720ce28ba122c00115d508fe1fe87bc84731ca475f4237838a06aa11ac335216619a49c4938b1112032205cc0b9203108c63269326844f065c02d4007883e19dc3a988110cbe001a112c06500c6064a008c56d00210036152800d0151085e25c901a8413012c8624205868e0f5c25f40a9840a2cec0548a71041227b413f834f0e5a0a4c10b42198c423a32104c2051676126c054c20911261f7415280a913da081459d821927122b9417f805314e10866102834f1675082605489ed1842081459d820906ea42f460c421794e2065c35c40a981523074610806b14e102a633f8c2114e209fc10782051676091415284a3111e1e7411881b1055e0d3c39580a90006045a054c20516760d3c33f80a90e550826122866d2031081e02c827a840b29c410293c1183908161228771040a40644438fb7060e29c2102c6d50549080e144864284032b1c7c38b9a83ef03140fb872f175107de06281f70e622e920fbc1f72036224c3ee85b1149907de36f8b8e801300242d541f58ab2160a0f8c34b0dc503160cb80c50e6619fc02d905f03e10316526872d03ee07d41a780c483eb07dc39983351592065c0fa41f7974a4f0458a41f5974a2e9c46f8b1512ba2e920f8cba9162a29341a3821504e62e3a0f6cf9720fe0f5425f40c5818a07b4756819700ba23ac0ac8b811ff63f5c06a80e30b2e10da062c1ed018a3ab20f6c34b149903165d38ac905fe3c7c627920908d6052c9a283530e623d0439b8ba50bf22e8a04bd131012e03120f5c76110ad07a6153811683cb059415541e383c6187c55385fd1551078e55187e71541077e1108704839f068c2fb41a7a386069a0e6c685230249941d291e9095a0e020b9c65502e5025e04b806c838f13f432187c8835b0a1c2ae40098e5e00220c7c0750402063a004c59f0011001e00381ac80b7001c02d41c5800e245a0ddc0070cb506e600386f6835f001c1d841ab800e1e620d3c0070f15068e0039350830b001c9864175800e1ee20acc0070b5d0526003850a81e7001c07940c1800e030209cc0070bb904d6003841c8263001c2ce4059800e016208ec0072659045e00381de821b001c7ff410b800e1682084c0070fc504060038fd881fb001c82640f9800e444207bc0070a6d03d6003829e81d3001c22340dd800e06e2069c007267d034600392288197001c10c4057800e015a064c0070649030e003887a8167001c803408b800e409a036c0070c81015600386d08013002429d80550116018438888930fba1cc4000806c815b1e3c42187908117000460b406d982616c4537406b89f248ca00ac01514ed015602a806b0e6201f41ae8b45278229ea035c00900aa14ec1a782af11d62acc398858b26f2417c4f4904122020cec07f802b011a10ac40e835d17a229ec2af884c80ab0554004853b07ee01ac0b28e511ca61cc40aa857b00aa221c448900d0ef2145c1ef851502e204e4067835d084d01ae0aa873100d60f7c414889100a901ae1a7873111d601ac2b689e906ba12245e6406b82aa0154443900d0a2e00045e24055a3aa48cc0db404d80ba0aa43fe4027800e3e92004c0070a92) (q (ReplayFast.packedGroup 6 0x1b54029834f0199030e09480b5015205dc5cd8b8f00a6021c344855701c20bfc56380ed0e52292c061828705263c62076c2a700ba3fec09e815903461ba40b4880100e60a6a070c0530d1202d404380a902ee04a475280ed22be03841018ef4828711b4789412985fa02d4054817700a61a245c780870aae03b4101812900ba0c2c18481a3032e3b5c74a8729245e0df2094d08f08d63a52076c0a900a61a2439980b5171e126c589834901864eac10040c3815202d40bb80530d121ccc0438339032e3aca05ac0c3015202d43978b9c816b2e6c02986d5016a03365898217149502d602980b50ce6030c054856d14960a1c82f86830cae2e5a05ac0c3015215b4029868916fe1cbc5ce80b503662c4a05ac0530d0e02d452540c39496030c05d8b7f1736033425480c301762dfc2bb857b006a154c0cb85431db103369a9834f00ae2c4c47b8ac681870d2c02982870d1203345bf80c3041e2e72061c5770d0e15ec09480ed0416434c0f58e971b321c6c06141298af604a40cb857b1d3236642a983c1006a4cf4254910d1f3504a62bd85990ec2400c0dd85111b4a15f46d440ed8af603b42cc90030376368a076c57b032e3a4a066c57b0d1210b42368495019a3a4c8f68dba819b16648018f811b45014e0668a4b1732014c5638b9b11ee2c4c113928a80a703340548a4b00a62e5c5cc805d00ae0a9c3968b9b173a1b540f889d101da08ac5898b95028617d485e8b8f22161a32066c7311731014e5cc80cd158e04a40ad8ac70e5a2e6c17f8b9d02e22e5485e88930fba014c5254171973a197c5cd873101520bfc36d860b135e07249aa8b7f0bb206c40b8803523aa223444387bb201a0afc36081cc82e32e6c17f857300c24a2c589415b958e2e6c5c7815b172a219c5ce873101523e1c21f887682b72e6c5c78ac70e5a1cc45ce8171015104a64e88129172a2e6c17f8a4b06960b2a094c60b0cb2091c48992a1273d03365cc80cd0e5a2e72066c129162601740668263172a1cc415381438152015408e84a1006a056c85e8553248104a602e80cd04c62e543268b9b0daa0aa407a811d094200d439880a90aa64a045bf85772515033639880a902ee2e6c5c786d5046901861a4835503ae1f5201ac0610232305c01a927d1825018601a8119182e01840278b39182a000c0a980cc806b0464030804f067e1cc46098119006a305a08ccc1500c20464571833913d6013c59c821314dd04660278b39022b0bfc1a4848f277d01860308c17025204544f58c1503b22b8c0278b390e5a304c46f8a6e822b018460b8c15022a1cb4609411580c2305c08a866717220a240278b39042204a41668c0f04d2097c8be81b115c61f6426d82fd252d04560948061182e0b346078723182a017412f8ae280c304543988060822b0454609803594de19d4323804f16720d1c14381ed1fea1e9442f8ae3006a1a4c0ea85f122ea1cdc6079069182104566098647009e2ce44f5828914de0a4c1a381ed1df61e943948119182a0b0478340618e161ccc030811513d607c45374115822a221c7db888f0ffe1ea44468c15040a300c054804f1672050c607864d14de0d1c25f9329053a1aec571867f052e17c42fa8c110bda17ac8d181d50726079c5e34143822a29bc4438fb7009e2ce425f9329053a08945714129809e2ce400488a2809f09240a18129009e05bc396829302e63a32027cc1502860aa402e8129009d092660a814305520174094824d009f305c1028c03009e0c5a0a1c12914de050c60b834b04920936397819684930d3c756414394de2b8c370812903e24f144f5412994de30540a18c1700c20d2c37189eb06662b8c0948f92828709240548a6f066e27ac001827f032e1cb41a58c130526050c32587f705dd092660a834f14de09243978c168493081460193530e6215b45e38c1313d219ec143865718210816102873109861b540548265046b155c89a4205898629bc36a870b1826085c59c81b314de0d2c1a78c13050e2f1c05d8205043e44c41498db8840b0d2c157834f050e0cc480d8873111e075410242298daa4074432417195763e1a0b7c05d046904a621f87d4800b0e942b58005025213a208ad1d51829033633f93c90daa1c444438fb7272a22443bc817102de224c3ee835506ae3e4c189885906060c1406682a3022a1d8c3d78b17051d00162b583a50009036631c863301870364061407180e204d2004c58b0b3e168c2cd8008844b072c08b42098a0e122a0efc66703561eca00cc0190451002600c8008833b00640ef40238032008a0ccc019079d065600c8408832300640c8413580321172092c0190249046e00c845681cb006422940d7803210f2064c0190559031600c82b68167006421c408b8032425203fc019082901a600c841280cf00641fc406580320eda031c0190191013e00c83a6809b00641c1404b80320dca024c019033100ae00c802a808b0064398928b0e5203d432e83ff00924e24396805d0cfe01147fe804d0659011600c80f50552017411180450a8a0d9425980b301a20c2c184833b00fe012c03b80e50cfa0e32026c1c501ba0daa024c01901ea19fc024804c808b1514022404b8fca4092024c4ad0216058a023c57b259a14641ee80c48077055c3238713110e40347db84c0803749ac9934019833a0194031804f0036) (ReplayFast.packedGroup 6 0x1742b68569021203d402e80dd0ad215b42b785930a9a0d3c9c4873100121cbc04c8323044644c4149802b0e7a0d9409e83e3025d03ce078834f00ba03cc4f4856d0ad203741d1811e825f0dfc4d3851b038e05cc87180e8823f0174084c1a71ff903ce1a7827501e615b40da80f481e709d49ba8ffd058e0d9a078c34f05520cc402e873100121cbc07881b3226103c6047860101e63a9a075c02f1b4d038e0c8853481ab04c428340cfa5460d6416940cba3ee105c75840c790121c348ea40c3855241dc02e832f243218fc0758054802f03fc23e813f002d022e3348441066e06f40614081855e059202fcf8d01950106067828901e100c60c980e301aa031c96380750116065c2bd81092622169c2d185970166047c5618691026e04bc04082e51e963c146bb8f451b8e3d1c01881f3008210d41df823f00be0e647a14081832e168c2cb857b016604dc040813a824710b41d4812282771f4478d4081832e169c2d18731258e01d42cb857b016604dc4f486170102376c0c38f5281031cc4040818706a236f2040cf5b0102189c78641379e6e370c79282e5030e3caa092d05f05c20d9a08fc1970af602cc2cb85a3258e01d4045811f26f20492097c13b026e386a092c33d0861042603a830c820f059413080931f3e041c0b040fb8b2206aa065c687019503ae28f8048808f0fdc02340e98dd60912059c72f0019012e02580b281b70acc01280ff067503160aa92c480b31964084867c8033031400c81b900c900be90a80db1d6a016400180db005e1064337405981b603ac0178059005e106406d856f0cdd016686c872900b216aa06cc0d901d103c60aa815316b503ae017839b005e106437e40db873600ba067c153094900be23a812501d603540978d491bca00bc0788431099e053c23b81931fae065c6ba85970b52148407d84c7019e0efc35581ef03e637fc06d9372825f03ac0b68475024a35340758475032e165c0bc852081d711d406a819308ea065c23a8d4f029a052c6ba8431025e05bc075414d88ea05340a7813f1c4601ec26184c7099239dc22a878882df07cc0f78e6101b6396a097c0cf02dd03ae0978475027e388c6f48d4f01d605340a7802f0d560efc0b7c5a91cdd036e121829080eb01d4302401781b6005c9794125827e489a08ccec51c5235640c192151b3d02e62ba9060811300249de4033867219a40b780e101f20492005d0bd110e3edc9ca888d105a223c84e86dd068e193405c82150cf217d400582dd04664524044835f006500fe396803f02320cd40b7872f13e229dc149827f0fe504660b881190e5e1c7c054800302ef065c39d417182321cbc054801d032e1a2a01fc49b007d030e10f93612166063c0e8403f818600fc2bd868907ee0a4c0d68543045d050e2ab8b3681973e747d087170e3605d2060c5530ab22ca2056c177147a05c451c8557015a291c89b8a36815b050c0bb8a3d02e228e42ab819f148a13cc3348197034a02b476b872d0e523b04060801d0b32032c1bd414382ee28f40b88a390aae067c52284f3028609f40d28197015b3b5c394857510023b04056910108960dea0d2c17702e2141a0a1c17702e2141c0a18177147a05c451c8557033e291427981a50522400c76b86a50e5215d40608ec1015a46c41bd41a582ee28f40b88a39148a13cc3db4143932605dc51e81711472155c0cf8a4509e6290c1498289010e3c6474a8575146a205c0a1419f947605c451c8177147a129c52284f3113105c60b88a47033e1cbc51e419f946e291427a857b02e2291c0cf8a21003a0bfc0898197024e1d2c4378df6833f291427a81310f2e28ea0b8ca4502e2290c51b8177147a17cc0cf84f50daa069451a85590afd06962bb83b282ef000451b417182e21cc451e417182e205dc51d41718cfe12a4937834502e2224c3ee8355148a0bfc02b8a2082ef29142a99287146d05c68cf8a368167057c05941698f8a369c0c38ed882b707041628a9d03ba490a094c22107e201b2076c6890c1e19844748689050e078a066c21d0562069412c40cb80ba068a01fc689007e032c24d81ad05261cbc00e81970eae4f3a065c0cb0faa3e5c0768307019a2d0a076ca37277e288a066c0cb0faa3e5c3eb882d060e2ad417f86db27be067c3978683156a0bfc34480a9003a065c7c3872b0e962cdc43782e72412313c82c81468197032c51b8b43156a0d2c7c940cb869216c41aa8a2305fe29e2061c72f015100fe05a803f03b214f429f816f0672017406680c303964a6440d80cb0339030e01a80c301da0d1c5af40ed96862cf432286d70bfa242c43087e90b8206c40f440c3818600d2066c1d90a7a14fc0b78035050e030e0618a36807f017401f8335070a0332070c6390e4e3ff2066c1ad032e086201fc667019a2d0c4de872f0c960a2405480e10fb220c40ff803f164a067c3438fe3041a28dc1a583ae81c326f414485c306b60d1417e82a704da18647fd8003083227a40e1823a819b017439786890cce02a40668035096a0fa429e87a7010e000c82485310962065c11b87df0d0e0dc40d68e96819b144c061c157032e059416140b581c22b1c5cd80c30e5e2e7436a80530c8e02d45c78057019a23ac2508b7f0ac208a45cb89e90ad24a0401a40e19736030c3978b9d00a60bfc9eb8a4a819b2e6c061872f173a)))) (q (q (ReplayFast.packedGroup 6 0x150c0a4806702720282010c33903b2004400084ad0956006401580a70a8500660148021003100ee12980070a350046008800100760072008c049007a00040cb8011009612d439684950c261a52025c03d009200040cb803b0022001c25a872d092a1a8434a4049807a00ec00880490aae156456a800717b901260008150807704c401d800100221cb405e804b092a017c38f804880bf00040cb82090165012e02b84b10002065c1f488950f66077c0258727036901260008011092a065c024800c807700040cb87290e5a017401d8001001a15cc00880010a0e3b040c087b508da000c11c87a7092900ee02f803b0002000a02fc001032e017c01d8eb50a3e015a02fc03b00a7000400e40498a0e13ea01dc72d007500f6000800c8077000401d8345007a065c024886f267a45a414c8734809300040088895092a00340cb87de807b00040cb800101aa00ec000800d0022225424a87de80770d144278001032e0d1401d8049095206d401e804b8952000400685070962004421d852702c2122c04c871d035e08dc22182e0809312a4000800d0a0e06d425786c700220cd409a83370646020c0258197254214bc24581e10e3a4c8c0d781c524b21254135826f00ee0e3201dc3450e5618dc26e4011802200040298507001a00ec0cb80490f261c7c75940498e5a15d4029853d0d0e000402e819700220fbc38d871f00da017c06481170352012404a845f0416073a02fc0530a4e015a029c57520c22bdc258800107de15d429a8687032e06ac38e8eb4802f005c0ce403b8e5a00ec00381b6807b1c7c29a403b800e000400885750076065c01e906116a100f6000800d0aae1eaa01dc575000200340088087000e065c3ed93c114f2066c54340399f2e41fc25f86b50e21001e000800d0572001c01c8001032e0074627920910de1cb48308146807300040cb87508023017c7d087170239001e00380390aa600040cb82b9003a0bfc08a8ea7189e482443792bf0e5a00443af849d006a3e840a140078002065c15c801d05fe1d2c627920910de4afc008872d000e127c29e81e4807300040cb82b9003a3b6415c80010e3e00b600e8eb68037000400d802d16ba0bfc00e8165032e1cb45ab8b5d00022d545ad85fd0e96313c8578eb91dba18ac38c80c105d203440a084fe805b000424d872d003a4f3c0cb8293004f05cc3ab401b861e000400d4025a6aa0e241e6807708b5007e012801f001a26fc00e8176804b26fc00e81971bf21064971866e803f044c4df800d003a065c76c855920c22b5a00dc2b9022a0a940b2819702a6007472b85571876049c2a78034802f009400f80dd009100560008732802744041288d9e802315ec0cb84fb0fbe0cf2007d3bd0b564a4c9514001801e004c00085970e5215a40b281530692392a000c0170026000439881530692004401a803b00290046009834902a6005c000800f0e62002400d8a7714f2191c36a8115264e0a14511888f110e265c02b88311f6e204c311802702620044536402793164ef407180b514ba0b6c5394011a24212c40ce8647264e223c0b0852f0126009c52e86872546177c2328a730bfa0042013c2290ac229d4341803d218e19ac05a401b82a633fc18382d904fa0a1c3e781b7112604547c4823113e22ba40298c2500ae4a3c0e584b10059005e00980010e621cbc53d8cff050e01f2009c001001e1cbc5a28001001e005c05686470025005e000800f04ed004e2d887d520fe4c9c5a140118c8e006a007c00f05fa0d9c36187310e5e06cc1a78009002e00442b48a41002610644f481590346042413a859901ea009c00086e515a61584570402785fa1002008c72f00120d3c00782fd002e1b0c1578731004e27a434185970072179407f91b120820e8c04d807b00220ca403691170cca0d0a01cc6c308320abc02e93890542068c03981a7066244b423a40278e5e00241a7800f05fa005c1b386c3004e09d407a4027855e17948d88079235d005e1b386c30ada1dd40958419156627a482f9379279e0e8c09282750c5a076c0fd825b02d5004e2b48134801f005c154834f27120174009859713d2169c2d4830f0e62002439781b320be4de49e78109052618b40d085890d224b1c03a8617004e1b0c19d82c7200a041400080b50ede0bb40d6800e804f1a441d4805d027e01c48d792ab0072048c0f18a6314ba29241da8a6a802f004c2cb87310e5e417c9bc93cf0c5a01d481d936f068604943618367002e1382009c01300123a9a009c0f10e5e0abc1a785e501e21cc4046908f069e004c39285690ada164c39781b3055e4824627887303fa027c8d781e1004d027e004809f0266108a04fc0af013d009e42391171226171c2e5810b004e03741b2802a813f1cc4004872f013e000405a409f85da05cc4d3818b01d1023600980f10ada1cc439781b3055e0d3c10f83310896482487a80090e1d004e078811f069e1cac31c862d0e6227a49bc872f03660abc904800921ea1a4400987751482012c225887302b6077416f829904b6027c07680f30231004e06d9209189e058c802808d06761d7495d8012823f03c49e7872f068503ce3988001069629da078c0f10e621cbc07981098366440207ac2a908fd03ce07a80f301e20aa41a780090e1e11fc004844b279e04c416481db02d103d607980f1069e) (ReplayFast.packedGroup 6 0x11c0b280271d6a14a49e1801701fe067400e8042802f011c0b2802700963ad42948815278610ec8d985bb04ae00f4028801680974b8c023403d803a485400c803c808f009c02580470096013406f8fb923ee3ab4724817b242a3672026c04b0e523ada025ceff004e012c7438f4a80970134025813f006101360268d93242a013c0a28e870861013e02692271b2501360bc8031027e05146c592150fd5012e0be81831c41012690a8475000e47da023c77f0eca3ee490a91f6804b15cc0244015804a005200bc017002901160c680148087092c00a404180b6005201ec61b002900e60258014806f040400a40358d4e0052016c6a30029007e33f8014803b197c00a401b8cb20052001c727063e03e400f800301860132009c687019d001e029921500420fdc01d84b1000e004c058813d262a1a5c9c8862902fe379c00680750ab2155c20780e71c9a203c72740138042014c01d83e9004612c4009801b0e4e01b200dc19d007d004e010866b007d002600180d6800b0024002400b806e3ad2004c013001615ec0cb803f1d6a002428f80570af60072004c00b0af6065c009803f1d6e155c2bd8041068a006c4e589a5001202940988042803700fc8ea888711263edc3ee83551f260bf400d89a9060e264200dc2a70262081c2878eb28027002c2bd819700260ae400f93cf097a0caa009c00b0af6065c05c8013003e26ac2ac802c8027002c0098557226e031c4f940138552017408e800b0af6065c4ed899901760d2c00980eb0006030a005c00b055e0d3c00090d7133a065c4ef807923b5002e000803f00160d144ce89c3042a09cc054400b800202dc4ce4005802a28240008a01114a011c02e8057094200f44e080451336006c2ab855913ea27740028035140a467c01c800b0de2223443b80ef101a1964145401b9412006c36a9135140101160008a0900361b5418a8a00807b011c50480011402011494589d30a9a3e24386803c808f282400089ad05fe018409089c0807b160410d804e805f3b6403b8da68007065c001803b005e369c26c8ec300ee1ca476c400380060d3c09a40258cbe1a8c03840178cbe005c125400f804214d2004c00900020a92004ca87007a00240fb807d110e3edc1838b51001e0114035400f807a15ec00e928b00d5002601e8653001e2d440048bdd08ce1d9c3ff883903e9003e2848306801300f40048c3b00be05543e08046801300240448009004a00842ba800f00d203da012c56300060132004cc0907de05740048059010214ac257800f00fe11e434080fd012201b40fb802513fe1964051877b189502061f785310006189202cc0090042148c00781890d0203f404881f9217e120402c400f807a01ac543400987de159c004815f150e149c0408567090e1a040b3800f0e2a02fa040c03d00d701ac0db4009801214c203ec03d233e302203cd13122020cc203bc17d1ca9001600283b280eb16143fc869680e300fc27d40678efe3ada003c0070635019600381be80c7001c2994055800e1692029c0070865012e00380e48093001c42e4041800e20ea01fc007067d00f60038c568077001c2a24037800e0d02019c007136d00a60038278804f001c19e4021800e152a00fc0070685005600380148023371c0c18e3c800f00840038011000200fc2a1801e80430084003833500ba004433380e1004e042c0c240278042001c33391d70b59001e01b801102ca009c0038620804f009c3ab8e8d004f001c396801100820b0a010c72d000e0a4c3968007007600040cb80531d320034008872d000e154c0138e8c8037086c01a401981b24362003c001001a006c0088001021e004400081970042126c0b280330032394c06280070051006600c80010a0d00ce0008197003a0064948402180360044010808b0002150a010c001032e0064008816500920b0a00dc01900220004010803306720cdc001819702ca00f400d876d00930044062800709e61e8200dc0110092006c55c8aed02a6155c72b40498aa600049484033806600de0008196806700040068019002200cc0038049009613cc10d8265007e2cdc0ab8e49006e015a025c0190002141c75940338002003400c80110cd2017c75b802d00ba00cc3928175018a3922010c01900220004010801d00960a940cb80551d6e017e2ab85531875015600081970096004419b8165018a1db2025c021000e01240038001032e006400685070f2649fa024c001032e007400c800d0a0e1e4c76b93c5005300040cb80190022059472985570f4100860ec833922ea26cc35481d90672017443881cb103626cc1c382210b32034c0cc4019804200440408001003200843648029003a065c08691f7242a00843648001032e1b3c04780850bed00a600c871f0002065c00e8028804300640088001032e0074010871f066e0594014ced91caa05f407540218032000400e81270e5a065c3348011004245a4437933d00520aac75a92150a861c5c050805509ae019414c80cc805319a40088165200a087c89d829900c64c2c12c40218032000400e81270e5a065c00686690022012423280290d0e04a402580210a863ad2025d00502c603fc1f540498002065c27d40298002065c0088465092a0904010c0cb1d690066153833903b201743348011000200cc02a8165003212b4255802100ca)) (q (ReplayFast.packedGroup 4 0x34003848b005a00649c6400b801e0034003801f01fe11f409e82e9236201ec039905f05e244340099121091600d401687370216004424b8045033a04440054013803e149c02b8012801f007c0988012801301740ba40078a0e12a42b9801f000e065400940078a0e007c9378573000e00dc004800f22ae12a499e8043003600a404280aa801f141c254800f004214c2007c31f002e141a004c0250a0d001e00f850724de15cc08d802680070004001803b000e065c20c8475242a00ba003c003032e00ec33740038012000c00e8539096212a409681410832065c3678023000a1ba43738049007e019402a823d013a00aa001c00701ae00740cb80b10006003a003c01d032e17dc29a800700cd007600e819707de18dc31880970bed009e0988004803b009c20c83e900120014098812d250a01cc327801c804f040c031401d804211d200bc4a9032a0012009d05f000900468908012800b00140cb8047000a005c0838027006204fc2cb80111e95005e7438005808e001490a806f004e059425e91b2800b005c013804702ca012c40a801d236600cc00286330c7203ea019d20922190016023802702ca012c40a801d236616ec00b8eb50a52144c21d80430036074c15d822d000a00ca00ec04702ca009c75a90f3013200040228020802f) (q (ReplayFast.packedGroup 1 0x65c0018001032e001400f804104cd000e0208002800b0004002819700810016001801f0e56065c003800d0016007c01c8005002a0022005c1970016) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33288 : (runProg 6 (evenMask 217) (s33288,get4 s33288 0) p33288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33288 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),Z5165,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R Z5750 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2679,(R Z7108 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z175,Z3864,Z175,Z175⟩,⟨Z1186,(R Z5279 u87 87),Z1186,Z1186⟩,⟨Z2059,Z5864,Z2059,Z2059⟩,⟨(R u117 Z2835 117),(R Z7406 u16 16),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4302 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,Z5399,Z1409,Z1409⟩,⟨Z2266,(R Z6454 u30 30),Z2266,Z2266⟩,⟨(R Z3075 u64 64),(R Z7646 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4702,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,Z5654,Z1735,Z1735⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6874 u46 46),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z5194 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1971,(R Z5772 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2728 53),(R Z7178 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4150 u106 106),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u57 Z1253 57),(R Z5299 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨Z2897,(R Z7436 u16 16),Z2897,Z2897⟩⟩,⟨⟨Z493,Z4478,Z493,Z493⟩,⟨Z1479,(R Z5529 u124 124),Z1479,Z1479⟩,⟨Z2323,(R Z6638 u46 46),Z2323,Z2323⟩,⟨Z3203,(R Z7689 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z814 1),(R Z5068 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z5673,Z1802,Z1802⟩,⟨Z2495,(R Z6938 u16 16),Z2495,Z2495⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R Z5230 u87 87),Z1110,Z1110⟩,⟨Z2003,Z5798,Z2003,Z2003⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7293 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4209 u87 87),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1311 u30 30),(R Z5337 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2162 u46 46),Z6222,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7456 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4546,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1551 u78 78),(R Z5547 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2395 u106 106),Z6728,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3337,(R Z7739 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z897,Z5107,Z897,Z897⟩,⟨(R u4 Z1837 4),Z5703,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,(R Z6982 u30 30),Z2582,Z2582⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3828,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1128,(R Z5260 u87 87),Z1128,Z1128⟩,⟨Z2028,Z5823,Z2028,Z2028⟩,⟨(R u117 Z2784 117),(R Z7339 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4242 u87 87) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R Z5373 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2233,(R Z6330 u16 16),Z2233,Z2233⟩,⟨(R u57 Z2953 57),(R Z7502 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4634,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2419 15),(R Z6790 u16 16),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3413,Z7800,Z3413,Z3413⟩⟩,⟨⟨(R u91 Z958 91),Z5142,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1888 53),Z5726,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2634,(R Z7038 u16 16),Z2634,Z2634⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z5169 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R (R Z5758 u106 106) u124 124),Z1954,Z1954⟩,⟨Z2692,(R Z7118 u30 30),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z193 1),Z3874,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1197 32),(R Z5283 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2065,Z6002,Z2065,Z2065⟩,⟨Z2859,(R Z7420 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z436,(R Z4382 u106 106),Z436,Z436⟩,⟨(R u91 Z1422 91),(R Z5409 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2290 u106 106),(R Z6478 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7650 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R Z4712 u124 124),(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R Z1760 u106 106),Z5659,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2481,(R Z6902 u16 16),Z2481,Z2481⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5201 u87 87),Z1076,Z1076⟩,⟨Z1975,(R Z5777 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2735 53),(R Z7193 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z270,Z4162,Z270,Z270⟩,⟨(R u121 Z1268 121),(R (R Z5304 u87 87) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6142,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2903 128),(R Z7441 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4502 u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1495 u125 125),Z5534,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2330,(R Z6658 u46 46),Z2330,Z2330⟩,⟨(R u128 (R u127 Z3247 127) 128),Z7700,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨(R u65 Z843 65),Z5074,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5678,Z1814,Z1814⟩,⟨(R u128 Z2500 128),(R Z6943 u16 16),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R Z5247 u87 87),Z1116,Z1116⟩,⟨Z2008,Z5803,Z2008,Z2008⟩,⟨(R u53 Z2756 53),(R (R Z7297 u16 16) u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4215 u87 87) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1326,Z5354,Z1326,Z1326⟩,⟨Z2198,Z6274,Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R (R Z7464 u16 16) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4573 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5552,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6744 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3352,(R Z7760 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z905,Z5111,Z905,Z905⟩,⟨(R u68 Z1853 68),(R Z5710 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2599,Z7001,Z2599,Z2599⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3832,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R (R Z5265 u87 87) u124 124),Z1134,Z1134⟩,⟨Z2033,(R Z5832 u124 124),Z2033,Z2033⟩,⟨(R u117 Z2788 117),Z7365,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,(R Z4247 u87 87),Z387,Z387⟩,⟨(R u91 Z1373 91),(R Z5378 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2240 u123 123),Z6350,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2977 121),(R Z7568 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4642,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2430 127),Z6818,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3424,(R Z7808 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z978 4),(R Z5148 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5732,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,(R Z7064 u46 46),Z2649,Z2649⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z5176,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,(R Z5763 u106 106),Z1962,Z1962⟩,⟨(R Z2714 u124 124),Z7140,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5288 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2072,Z6018,Z2072,Z2072⟩,⟨(R Z2880 u64 64),(R Z7426 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4403,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1469 u30 30),Z5521,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6526,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7663 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z5057 u87 87),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R Z1764 u106 106),(R Z5664 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2487,(R Z6917 u16 16),Z2487,Z2487⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5206 u87 87),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1982,(R (R Z5783 u106 106) u124 124),Z1982,Z1982⟩,⟨(R u117 Z2740 117),(R (R Z7198 u16 16) u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4176,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5310 u87 87) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),(R Z6154 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),(R (R Z7447 u16 16) u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4520,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1499 u125 125),Z5538,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),Z6678,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z7719 u46 46),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z864,Z5082,Z864,Z864⟩,⟨(R u4 Z1822 4),Z5685,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6961 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3799,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1120,(R Z5251 u87 87),Z1120,Z1120⟩,⟨Z2013,(R Z5808 u124 124),Z2013,Z2013⟩,⟨(R u53 Z2760 53),(R Z7301 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4226 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,(R Z5360 u124 124),Z1331,Z1331⟩,⟨Z2213,(R Z6298 u16 16),Z2213,Z2213⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z7475 u16 16) u46 46),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨Z599,(R Z4582 u106 106),Z599,Z599⟩,⟨(R u32 Z1611 32),(R Z5556 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2403,(R Z6780 u16 16),Z2403,Z2403⟩,⟨Z3359,Z7782,Z3359,Z3359⟩⟩,⟨⟨Z914,(R Z5128 u106 106),Z914,Z914⟩,⟨(R u68 Z1860 68),(R Z5715 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2603,Z7006,Z2603,Z2603⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3840,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1150,(R (R Z5270 u87 87) u106 106),Z1150,Z1150⟩,⟨Z2044,(R Z5840 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2807 53),Z7385,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),Z5386,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2245,(R Z6386 u46 46),Z2245,Z2245⟩,⟨(R u57 Z3001 57),Z7635,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z4664 u124 124),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1715,Z5575,Z1715,Z1715⟩,⟨Z2438,(R Z6825 u46 46),Z2438,Z2438⟩,⟨Z3430,(R Z7827 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z986 4),(R Z5153 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5739,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,(R (R Z7072 u16 16) u30 30),Z2666,Z2666⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z5183,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R Z5768 u106 106),Z1966,Z1966⟩,⟨(R Z2718 u124 124),Z7160,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4123 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5294 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2079,Z6074,Z2079,Z2079⟩,⟨Z2891,(R Z7431 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4408,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1473,Z5525,Z1473,Z1473⟩,⟨(R Z2319 u46 46),Z6602,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 Z3197 128),Z7679,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5064 u87 87),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1788,(R Z5668 u106 106),Z1788,Z1788⟩,⟨Z2491,(R Z6934 u16 16),Z2491,Z2491⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3761,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,(R Z5226 u87 87),Z1104,Z1104⟩,⟨Z1998,Z5792,Z1998,Z1998⟩,⟨(R u117 Z2745 117),(R Z7228 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4198 u87 87),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1288,Z5332,Z1288,Z1288⟩,⟨(R Z2157 u46 46),Z6182,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2921 57),(R (R Z7451 u16 16) u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4538,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1544,(R Z5543 u106 106),Z1544,Z1544⟩,⟨(R Z2347 u125 125),(R Z6716 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,(R Z7735 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z887,Z5103,Z887,Z887⟩,⟨(R u4 Z1831 4),Z5691,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6973,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3809,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1124,(R (R Z5255 u87 87) u124 124),Z1124,Z1124⟩,⟨Z2024,Z5817,Z2024,Z2024⟩,⟨(R u117 Z2780 117),(R Z7305 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4235 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,Z5366,Z1337,Z1337⟩,⟨Z2220,(R Z6314 u16 16),Z2220,Z2220⟩,⟨(R u57 Z2949 57),(R (R Z7483 u16 16) u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4612 u124 124),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5561,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u15 Z2410 15),(R Z6784 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3380,(R Z7791 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R Z941 u27 27),Z5134,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨Z2609,(R Z7018 u46 46),Z2609,Z2609⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3860,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1154,Z1154⟩,⟨Z2053,Z5848,Z2053,Z2053⟩,⟨(R u53 Z2819 53),(R Z7399 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4286,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5392,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2256,Z6425,Z2256,Z2256⟩,⟨Z3062,Z7641,Z3062,Z3062⟩⟩,⟨⟨(R u15 Z718 15),(R Z4682 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1724,(R Z5581 u124 124),Z1724,Z1724⟩,⟨(R Z2449 u79 79),Z6850,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3456,(R Z7843 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z999 68),Z5159,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1925,(R Z5744 u124 124),Z1925,Z1925⟩,⟨Z2671,(R (R Z7078 u16 16) u46 46),Z2671,Z2671⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),Z5166,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),(R Z5753 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2680,Z7109,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z176 1),Z3866,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1187 32),(R Z5280 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2060,(R Z5866 u124 124),Z2060,Z2060⟩,⟨(R u127 (R u117 Z2843 117) 127),(R Z7408 u16 16),(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4304 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1412 32),(R Z5400 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2267,Z6469,Z2267,Z2267⟩,⟨(R Z3078 u64 64),(R Z7647 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4709 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1736,Z5655,Z1736,Z1736⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6878 u46 46),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5198 u87 87) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R Z5774 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2729 53),(R Z7184 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4158,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u57 Z1254 57),(R (R Z5300 u87 87) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),(R Z6110 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2899 128),(R Z7438 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z517 u27 27),Z4482,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1481,Z5530,Z1481,Z1481⟩,⟨Z2325,Z6642,Z2325,Z2325⟩,⟨(R Z3209 u125 125),(R Z7692 u30 30),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5069 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z5675,Z1803,Z1803⟩,⟨(R u128 Z2496 128),(R Z6940 u16 16),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R Z5231 u87 87),Z1113,Z1113⟩,⟨Z2004,(R Z5799 u124 124),Z2004,Z2004⟩,⟨Z2753,(R Z7294 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4210 u87 87),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R Z1314 u30 30),Z5338,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2189,(R Z6234 u16 16),Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R (R Z7457 u16 16) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4554 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5548 u106 106) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6738 u30 30),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3339,(R (R Z7744 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨Z899,Z5108,Z899,Z899⟩,⟨(R u4 Z1838 4),(R Z5705 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2585,(R Z6988 u46 46),Z2585,Z2585⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1130,(R Z5262 u87 87),Z1130,Z1130⟩,⟨Z2029,Z5826,Z2029,Z2029⟩,⟨(R u117 Z2785 117),(R Z7349 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4243 u87 87) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1369 91),(R Z5374 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2236 u123 123),(R (R Z6334 u16 16) u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2954 57),Z7506,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4637 u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2422 u63 63),(R Z6791 u16 16),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3417,Z7803,Z3417,Z3417⟩⟩,⟨⟨(R Z966 u87 87),Z5144,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1891 53),Z5727,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2635,(R Z7043 u30 30),Z2635,Z2635⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),Z5172,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,(R Z5759 u106 106),Z1957,Z1957⟩,⟨Z2693,Z7119,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1200 32),(R Z5285 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2068,Z6006,Z2068,Z2068⟩,⟨Z2865,(R Z7423 u16 16),Z2865,Z2865⟩⟩,⟨⟨Z440,Z4387,Z440,Z440⟩,⟨(R u91 Z1423 91),(R Z5412 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6493 u30 30),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩,⟨⟨(R (R u15 Z727 15) u16 16),Z4713,(R (R u15 Z727 15) u16 16),(R (R u15 Z727 15) u16 16)⟩,⟨Z1761,(R Z5660 u124 124),Z1761,Z1761⟩,⟨(R u128 Z2483 128),(R Z6907 u30 30),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5203 u87 87),Z1082,Z1082⟩,⟨Z1976,(R Z5779 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2736 53),(R Z7194 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4166,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5305 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6145,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,(R Z7442 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R u91 Z535 91),(R Z4503 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1496 u125 125),Z5535,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,Z6662,Z2334,Z2334⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7701 u46 46),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z849 65),Z5077,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5680,Z1815,Z1815⟩,⟨Z2502,(R Z6944 u16 16),Z2502,Z2502⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1117,(R (R Z5248 u87 87) u106 106),Z1117,Z1117⟩,⟨Z2010,(R Z5804 u124 124),Z2010,Z2010⟩,⟨(R u53 Z2757 53),(R Z7298 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4218 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1327,Z5355,Z1327,Z1327⟩,⟨Z2207,(R Z6278 u46 46),Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R Z7465 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4574 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5553,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6754 u30 30),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3353,(R (R Z7763 u30 30) u46 46),Z3353,Z3353⟩⟩,⟨⟨Z908,(R Z5112 u124 124),Z908,Z908⟩,⟨(R u68 Z1854 68),(R Z5712 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2600,Z7003,Z2600,Z2600⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R Z5266 u87 87),Z1135,Z1135⟩,⟨Z2035,Z5833,Z2035,Z2035⟩,⟨(R u117 Z2789 117),(R Z7366 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4248 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R (R Z5379 u106 106) u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2241 u123 123),Z6354,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2979 121),(R Z7574 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4658,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1703 65),Z5572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,(R Z6819 u30 30),Z2432,Z2432⟩,⟨Z3425,Z7810,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z980 4),(R Z5149 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5734,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2660 u123 123),(R Z7069 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),Z5179,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1963,(R Z5764 u106 106),Z1963,Z1963⟩,⟨Z2715,Z7146,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5289 u87 87) u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2076,(R Z6042 u16 16),Z2076,Z2076⟩,⟨(R Z2881 u64 64),(R Z7428 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4405,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1470 u30 30),(R Z5522 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,(R Z6550 u30 30),Z2295,Z2295⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7673,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5059 u87 87),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1765,(R Z5665 u106 106),Z1765,Z1765⟩,⟨(R u128 Z2488 128),(R Z6922 u30 30),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5223 u87 87),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1984,(R Z5784 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R Z7199 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4178 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5329,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u106 106),Z6158,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2917 57),(R (R Z7448 u16 16) u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4526,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1531,(R Z5539 u124 124),Z1531,Z1531⟩,⟨(R Z2344 u125 125),Z6682,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),Z7720,(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨Z879,Z5084,Z879,Z879⟩,⟨(R u4 Z1825 4),Z5687,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6965,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3559⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3801,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1121,(R Z5252 u87 87),Z1121,Z1121⟩,⟨Z2014,(R Z5811 u124 124),Z2014,Z2014⟩,⟨(R u53 Z2761 53),(R Z7302 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4230 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,(R Z5363 u106 106),Z1334,Z1334⟩,⟨Z2216,(R Z6302 u16 16),Z2216,Z2216⟩,⟨Z2946,(R Z7476 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4600,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5557,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u15 Z2405 15),(R Z6781 u16 16),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3372,(R Z7783 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z915,Z5130,Z915,Z915⟩,⟨(R u68 Z1862 68),Z5717,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2606,Z7009,Z2606,Z2606⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,(R (R Z5271 u87 87) u106 106),Z1151,Z1151⟩,⟨Z2046,Z5841,Z2046,Z2046⟩,⟨(R u53 Z2809 53),(R Z7388 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z401 1),Z4278,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5387 u124 124),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2248,Z6394,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z7637,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4666,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1717,Z5577,Z1717,Z1717⟩,⟨(R u127 Z2439 127),Z6833,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3451,(R Z7833 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5154 u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R Z5740 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,(R Z7073 u16 16),Z2667,Z2667⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z5187 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1968,(R Z5769 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2721 53),(R Z7163 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4124 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1234 u96 96),(R (R Z5295 u87 87) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2080,Z6077,Z2080,Z2080⟩,⟨(R u128 Z2893 128),(R Z7432 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4410 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1474,Z5526,Z1474,Z1474⟩,⟨(R Z2320 u46 46),(R Z6614 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3198 128),(R Z7682 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5065 u87 87),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1789,(R (R Z5669 u106 106) u124 124),Z1789,Z1789⟩,⟨(R u128 Z2492 128),(R Z6935 u16 16),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z5227 u87 87),Z1105,Z1105⟩,⟨Z2000,(R Z5793 u124 124),Z2000,Z2000⟩,⟨(R u117 Z2747 117),Z7229,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4199 u87 87),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1302,Z5333,Z1302,Z1302⟩,⟨(R Z2159 u46 46),Z6206,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2922 57),(R Z7453 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4539,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5544 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2376,Z6722,Z2376,Z2376⟩,⟨Z3331,(R Z7736 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z888,Z5104,Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z5695 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3823,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,(R Z5256 u87 87),Z1125,Z1125⟩,⟨Z2025,Z5819,Z2025,Z2025⟩,⟨(R u117 Z2781 117),(R Z7316 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4238 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,Z5369,Z1338,Z1338⟩,⟨Z2222,(R Z6318 u16 16),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R Z7484 u16 16) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4614,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5562,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2412,(R Z6787 u16 16),Z2412,Z2412⟩,⟨Z3382,(R Z7792 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z942 u27 27),Z5139,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1874 53),Z5721,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2611,(R Z7023 u46 46),Z2611,Z2611⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R (R Z5275 u87 87) u106 106),Z1155,Z1155⟩,⟨Z2054,(R Z5850 u124 124),Z2054,Z2054⟩,⟨(R u53 Z2822 53),(R Z7400 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5393,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2258,Z6442,Z2258,Z2258⟩,⟨Z3072,(R Z7643 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z719 15),(R Z4683 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1726,Z5582,Z1726,Z1726⟩,⟨Z2454,(R Z6859 u46 46),Z2454,Z2454⟩,Z3458⟩,⟨⟨(R u68 Z1002 68),Z5160,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨Z2675,(R Z7079 u16 16),Z2675,Z2675⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),Z5167,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),(R Z5754 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2681,Z7112,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z180 1),Z3868,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1190 32),(R Z5281 u87 87),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2061,(R Z5869 u124 124),Z2061,Z2061⟩,⟨(R u117 Z2844 117),(R (R Z7413 u16 16) u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1413 32),Z5401,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2275,Z6471,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7648 u30 30) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4710 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1738,Z5656,Z1738,Z1738⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6886 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5199 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R Z5775 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2731 53),(R Z7190 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z4159,Z251,Z251⟩,⟨(R Z1256 u27 27),(R Z5301 u87 87),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2900 128),(R Z7439 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u91 Z522 91),Z4498,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1485,(R Z5532 u106 106),Z1485,Z1485⟩,⟨Z2326,Z6646,Z2326,Z2326⟩,⟨(R u128 (R u127 Z3245 127) 128),(R (R Z7693 u30 30) u46 46),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5070 u87 87) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,Z5676,Z1808,Z1808⟩,⟨(R u128 Z2497 128),(R Z6941 u16 16),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R Z5232 u87 87) u124 124),Z1114,Z1114⟩,⟨Z2005,Z5800,Z2005,Z2005⟩,⟨(R u53 Z2754 53),(R Z7295 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4211 u87 87),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1316,Z5352,Z1316,Z1316⟩,⟨Z2194,Z6266,Z2194,Z2194⟩,⟨(R u121 Z2932 121),(R Z7458 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4562 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R Z5549 u106 106),Z1553,Z1553⟩,⟨(R (R Z2397 u78 78) u106 106),Z6740,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3341,(R (R Z7755 u30 30) u46 46),Z3341,Z3341⟩⟩,⟨⟨Z901,Z5109,Z901,Z901⟩,⟨(R u68 Z1848 68),(R Z5708 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2597,(R Z6992 u30 30),Z2597,Z2597⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1131,(R Z5263 u87 87),Z1131,Z1131⟩,⟨Z2030,Z5828,Z2030,Z2030⟩,⟨(R u117 Z2786 117),(R (R Z7358 u30 30) u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4245 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1370 91),(R Z5375 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2238 u123 123),(R Z6338 u16 16),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2955 57),Z7540,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4638 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z6800,Z2428,Z2428⟩,⟨Z3420,Z7805,Z3420,Z3420⟩⟩,⟨⟨Z970,(R Z5145 u124 124),Z970,Z970⟩,⟨(R u117 Z1900 117),(R Z5729 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2639,(R Z7049 u46 46),Z2639,Z2639⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z5174,Z1023,Z1023⟩,⟨Z1959,(R Z5761 u106 106),Z1959,Z1959⟩,⟨Z2704,(R Z7124 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1202 32),(R Z5286 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2070,Z6010,Z2070,Z2070⟩,⟨Z2872,(R (R Z7424 u16 16) u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u14 Z446 14),Z4398,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5413,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6509,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7656 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4714,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R Z1762 u106 106),Z5661,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2484,Z6910,Z2484,Z2484⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨Z1088,(R Z5204 u87 87),Z1088,Z1088⟩,⟨Z1977,(R (R Z5780 u106 106) u124 124),Z1977,Z1977⟩,⟨(R u117 Z2737 117),(R Z7196 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4168,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5307 u87 87) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6146,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2905 128),(R (R Z7444 u16 16) u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4506,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1497 u125 125),Z5536,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,Z6666,Z2336,Z2336⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7706,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z5080,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z5682,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6947,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R Z5249 u87 87),Z1118,Z1118⟩,⟨Z2011,Z5805,Z2011,Z2011⟩,⟨(R u53 Z2758 53),(R Z7299 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4222 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1329,Z5356,Z1329,Z1329⟩,⟨Z2210,Z6282,Z2210,Z2210⟩,⟨(R u121 Z2943 121),(R Z7468 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4575 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1567 15),Z5554,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2401,(R Z6760 u46 46),Z2401,Z2401⟩,⟨Z3355,Z7776,Z3355,Z3355⟩⟩,⟨⟨Z911,Z5113,Z911,Z911⟩,⟨(R u68 Z1857 68),(R Z5713 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2601,Z7004,Z2601,Z2601⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R (R Z5268 u87 87) u106 106),Z1137,Z1137⟩,⟨Z2038,(R Z5835 u124 124),Z2038,Z2038⟩,⟨Z2805,(R Z7379 u46 46),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z392 1),Z4258,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),Z5382,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R Z7601 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4660,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1706,Z5573,Z1706,Z1706⟩,⟨(R u127 Z2433 127),Z6821,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3427,(R Z7812 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z982 4),(R Z5150 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R Z5735 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2661 u123 123),(R Z7070 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z5180 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1964,(R (R Z5765 u106 106) u124 124),Z1964,Z1964⟩,⟨(R Z2716 u124 124),(R Z7154 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1231 u87 87),(R Z5290 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2077,Z6046,Z2077,Z2077⟩,⟨(R Z2883 u64 64),(R Z7429 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z464,Z4406,Z464,Z464⟩,⟨(R Z1471 u30 30),Z5523,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2316 u46 46),(R (R Z6554 u30 30) u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7674 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5061 u87 87),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1782,(R Z5666 u106 106),Z1782,Z1782⟩,⟨Z2489,(R Z6928 u46 46),Z2489,Z2489⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1102 u30 30),(R Z5224 u87 87),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1986,(R (R Z5786 u106 106) u124 124),Z1986,Z1986⟩,⟨(R u117 Z2742 117),(R Z7200 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z4182,Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5330 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,Z6162,Z2140,Z2140⟩,⟨(R u57 Z2918 57),(R (R (R Z7449 u16 16) u30 30) u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4530,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,Z5540,Z1533,Z1533⟩,⟨(R Z2345 u125 125),(R Z6690 u46 46),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3317,(R Z7723 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z882,(R Z5085 u124 124),Z882,Z882⟩,⟨(R u4 Z1827 4),Z5689,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6967 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3560⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,(R Z5253 u87 87),Z1122,Z1122⟩,⟨Z2021,Z5812,Z2021,Z2021⟩,⟨(R u53 Z2762 53),(R (R Z7303 u16 16) u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4231 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,Z5364,Z1335,Z1335⟩,⟨Z2217,(R Z6306 u16 16),Z2217,Z2217⟩,⟨(R u57 Z2947 57),(R (R Z7479 u16 16) u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4604,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5559,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2406,(R Z6782 u16 16),Z2406,Z2406⟩,⟨Z3373,Z7784,Z3373,Z3373⟩⟩,⟨⟨Z917,Z5131,Z917,Z917⟩,⟨(R u68 Z1863 68),Z5718,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2607,Z7010,Z2607,Z2607⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3858,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1152,(R (R Z5272 u87 87) u106 106),Z1152,Z1152⟩,⟨Z2051,Z5845,Z2051,Z2051⟩,⟨(R u53 Z2810 53),Z7389,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4282,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5390,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2254,Z6406,Z2254,Z2254⟩,⟨(R u57 Z3013 57),Z7638,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4668,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1718,(R Z5578 u124 124),Z1718,Z1718⟩,⟨(R u127 Z2441 127),(R Z6835 u46 46),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3452,Z7835,Z3452,Z3452⟩⟩,⟨⟨(R u4 Z989 4),Z5157,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5741,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2668,(R Z7076 u16 16),Z2668,Z2668⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3730,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z5188,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,(R Z5770 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2724 53),(R Z7167 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z4126,Z225,Z225⟩,⟨Z1235,(R Z5296 u87 87),Z1235,Z1235⟩,⟨Z2081,Z6082,Z2081,Z2081⟩,⟨(R u128 Z2894 128),(R (R Z7434 u16 16) u30 30),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4414,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1475,Z5527,Z1475,Z1475⟩,⟨Z2321,Z6630,Z2321,Z2321⟩,⟨(R u128 Z3199 128),Z7685,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5066 u87 87),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1790,(R Z5670 u106 106),Z1790,Z1790⟩,⟨Z2493,(R (R Z6936 u16 16) u30 30),Z2493,Z2493⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,(R Z5228 u87 87),Z1107,Z1107⟩,⟨Z2001,Z5794,Z2001,Z2001⟩,⟨(R u117 Z2748 117),(R (R Z7253 u30 30) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z304,(R Z4206 u87 87),Z304,Z304⟩,⟨Z1308,Z5335,Z1308,Z1308⟩,⟨Z2160,Z6214,Z2160,Z2160⟩,⟨(R u57 Z2926 57),(R Z7454 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4542 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5545 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2382,Z6724,Z2382,Z2382⟩,⟨Z3333,(R (R Z7737 u30 30) u46 46),Z3333,Z3333⟩⟩,⟨⟨Z890,(R Z5105 u106 106),Z890,Z890⟩,⟨(R u4 Z1834 4),Z5698,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,(R Z6978 u46 46),Z2576,Z2576⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3826,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1126,(R (R Z5258 u87 87) u106 106),Z1126,Z1126⟩,⟨Z2026,(R Z5820 u124 124),Z2026,Z2026⟩,⟨(R u117 Z2782 117),(R Z7333 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4240 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,(R Z5370 u124 124),Z1339,Z1339⟩,⟨Z2224,(R Z6322 u16 16),Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z7486 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z644,Z4622,Z644,Z644⟩,⟨(R u1 Z1663 1),(R Z5563 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2414 15),(R Z6788 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3385,Z7794,Z3385,Z3385⟩⟩,⟨⟨(R u91 Z945 91),Z5140,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1879 53),(R Z5722 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,Z7028,Z2613,Z2613⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3862,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R Z5277 u87 87),Z1182,Z1182⟩,⟨Z2055,Z5858,Z2055,Z2055⟩,⟨(R u117 Z2833 117),(R (R Z7401 u16 16) u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z5394 u124 124),Z1394,Z1394⟩,⟨Z2259,Z6450,Z2259,Z2259⟩,⟨(R Z3073 u64 64),(R Z7644 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4686,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1729,(R Z5584 u124 124),Z1729,Z1729⟩,⟨Z2459,(R Z6865 u46 46),Z2459,Z2459⟩,Z3460⟩,⟨⟨(R u68 Z1004 68),Z5161,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R Z5747 u124 124),Z1937,Z1937⟩,⟨Z2677,(R Z7080 u16 16),Z2677,Z2677⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),Z5168,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,(R Z5757 u106 106),Z1951,Z1951⟩,⟨Z2683,(R Z7114 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z186 1),Z3873,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1191 32),(R (R Z5282 u87 87) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2064,(R Z5970 u16 16),Z2064,Z2064⟩,⟨(R u127 (R u117 Z2846 117) 127),(R Z7414 u16 16),(R u127 (R u117 Z2846 117) 127),(R u127 (R u117 Z2846 117) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4379,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u27 27),(R Z5405 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6477 u46 46),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7649 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4711 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1744,Z5658,Z1744,Z1744⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6895,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u87 87),(R Z5200 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1974,(R (R Z5776 u106 106) u124 124),Z1974,Z1974⟩,⟨(R u53 Z2732 53),(R (R Z7192 u16 16) u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z264,Z4160,Z264,Z264⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5303 u87 87),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2095 57),Z6122,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2902 128),(R (R Z7440 u16 16) u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z523,(R Z4501 u124 124),Z523,Z523⟩,⟨Z1487,Z5533,Z1487,Z1487⟩,⟨Z2328,Z6654,Z2328,Z2328⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7694 u30 30),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5071 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R Z5677 u124 124),Z1813,Z1813⟩,⟨(R u128 Z2499 128),(R (R Z6942 u16 16) u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R Z5233 u87 87),Z1115,Z1115⟩,⟨Z2007,Z5802,Z2007,Z2007⟩,⟨(R u53 Z2755 53),(R Z7296 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,(R (R Z4214 u87 87) u106 106),Z334,Z334⟩,⟨Z1325,(R Z5353 u106 106),Z1325,Z1325⟩,⟨Z2196,Z6270,Z2196,Z2196⟩,⟨(R u121 Z2933 121),(R Z7459 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4564 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1555 32),Z5551,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2398 u78 78),Z6742,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3351,(R (R Z7759 u30 30) u46 46),Z3351,Z3351⟩⟩,⟨⟨Z903,Z5110,Z903,Z903⟩,⟨(R u68 Z1851 68),(R Z5709 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2598,(R (R Z6997 u30 30) u46 46),Z2598,Z2598⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3831,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1132,(R Z5264 u87 87),Z1132,Z1132⟩,⟨Z2032,Z5830,Z2032,Z2032⟩,⟨(R u117 Z2787 117),(R Z7360 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,(R Z4246 u87 87),Z384,Z384⟩,⟨(R u91 Z1372 91),(R Z5376 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2239 u123 123),(R Z6342 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2956 57),Z7554,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4639 u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5569 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,Z6812,Z2429,Z2429⟩,⟨Z3422,Z7806,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z973 4),Z5146,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z5730,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2645,(R Z7053 u16 16),Z2645,Z2645⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z5175 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,(R Z5762 u106 106),Z1961,Z1961⟩,⟨(R Z2713 u124 124),(R (R Z7133 u30 30) u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1205,(R Z5287 u87 87),Z1205,Z1205⟩,⟨Z2071,(R Z6014 u46 46),Z2071,Z2071⟩,⟨Z2878,(R Z7425 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z447 14),Z4401,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1447,(R Z5415 u124 124),Z1447,Z1447⟩,⟨(R Z2293 u124 124),(R Z6518 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7657,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4722 u124 124),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R Z1763 u106 106),(R Z5663 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u128 Z2486 128),(R Z6913 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3754,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1097 u30 30),(R (R Z5205 u87 87) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1978,(R Z5781 u106 106),Z1978,Z1978⟩,⟨(R u117 Z2738 117),(R Z7197 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z277,Z4174,Z277,Z277⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5308 u87 87),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z6150,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,(R (R Z7445 u16 16) u30 30),Z2908,Z2908⟩⟩,⟨⟨Z546,(R Z4514 u106 106),Z546,Z546⟩,⟨(R Z1498 u125 125),Z5537,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,(R Z6674 u46 46),Z2339,Z2339⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7708 u46 46),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z859,Z5081,Z859,Z859⟩,⟨Z1818,(R Z5684 u124 124),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6953,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R Z5250 u87 87),Z1119,Z1119⟩,⟨Z2012,Z5807,Z2012,Z2012⟩,⟨(R u53 Z2759 53),(R Z7300 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4223 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1330,Z5359,Z1330,Z1330⟩,⟨Z2212,(R Z6294 u16 16),Z2212,Z2212⟩,⟨(R u121 Z2944 121),(R Z7471 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4578 u106 106) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5555,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2402,(R Z6775 u46 46),Z2402,Z2402⟩,⟨Z3357,Z7779,Z3357,Z3357⟩⟩,⟨⟨Z913,Z5127,Z913,Z913⟩,⟨(R u68 Z1859 68),(R (R Z5714 u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2602,(R Z7005 u46 46),Z2602,Z2602⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R (R Z5269 u87 87) u106 106),Z1146,Z1146⟩,⟨Z2039,Z5839,Z2039,Z2039⟩,⟨Z2806,(R Z7384 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z395 1),Z4270,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1379 91),Z5383,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2243,Z6377,Z2243,Z2243⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7633 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4662 u124 124),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z5574 u124 124),Z1712,Z1712⟩,⟨(R u127 Z2435 127),Z6823,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3428,(R Z7819 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z984 4),(R Z5151 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z5736,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2665 u123 123),(R Z7071 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),Z5181,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1965,(R Z5766 u106 106),Z1965,Z1965⟩,⟨(R Z2717 u124 124),(R Z7159 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4122 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5292 u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2078,Z6058,Z2078,Z2078⟩,⟨(R Z2885 u64 64),(R (R Z7430 u16 16) u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4407,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1472 u30 30),Z5524,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2318 u46 46),Z6577,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3196 128),(R Z7678 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5063 u87 87) u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1787,(R Z5667 u106 106),Z1787,Z1787⟩,⟨(R u128 Z2490 128),(R Z6932 u16 16),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3760,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,(R (R Z5225 u87 87) u106 106),Z1103,Z1103⟩,⟨Z1995,Z5789,Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z7209,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4190 u87 87),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1280 121),Z5331,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z6174 u16 16),Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R (R Z7450 u16 16) u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4537,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1535,(R Z5542 u106 106),Z1535,Z1535⟩,⟨(R Z2346 u125 125),(R Z6694 u46 46),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,(R Z7727 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z885,Z5086,Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z5690 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6972 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1123,(R Z5254 u87 87),Z1123,Z1123⟩,⟨Z2023,(R Z5814 u124 124),Z2023,Z2023⟩,⟨(R u53 Z2763 53),(R Z7304 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4234 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,Z5365,Z1336,Z1336⟩,⟨Z2219,(R (R Z6310 u16 16) u30 30),Z2219,Z2219⟩,⟨(R u57 Z2948 57),(R Z7480 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4606,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5560,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u15 Z2408 15),(R (R Z6783 u16 16) u30 30),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3375,(R Z7787 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z938 u27 27),Z5132,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),Z5719,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2608,Z7013,Z2608,Z2608⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3859,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R (R Z5273 u87 87) u106 106),Z1153,Z1153⟩,⟨Z2052,(R Z5847 u124 124),Z2052,Z2052⟩,⟨(R u53 Z2818 53),(R Z7392 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4284,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5391,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2255,Z6422,Z2255,Z2255⟩,⟨Z3061,(R Z7639 u46 46),Z3061,Z3061⟩⟩,⟨⟨(R u15 Z717 15),Z4678,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1720,Z5579,Z1720,Z1720⟩,⟨(R u127 Z2444 127),(R (R Z6844 u30 30) u46 46),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3454,(R Z7837 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z990 4),Z5158,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨Z2670,(R Z7077 u16 16),Z2670,Z2670⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3732,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5190 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1970,(R (R Z5771 u106 106) u124 124),Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R Z7173 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z4134,Z228,Z228⟩,⟨(R u57 Z1242 57),(R Z5298 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,(R Z6086 u46 46),Z2082,Z2082⟩,⟨(R u128 Z2896 128),(R Z7435 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4474 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1476,Z5528,Z1476,Z1476⟩,⟨Z2322,Z6634,Z2322,Z2322⟩,⟨(R u128 Z3200 128),(R Z7688 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z811,(R Z5067 u87 87),Z811,Z811⟩,⟨Z1796,Z5672,Z1796,Z1796⟩,⟨(R u128 Z2494 128),(R Z6937 u16 16),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3533⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z1108,(R Z5229 u87 87),Z1108,Z1108⟩,⟨Z2002,Z5797,Z2002,Z2002⟩,⟨(R u117 Z2751 117),(R Z7261 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4207 u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1310 u30 30),Z5336,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2161 u46 46),(R Z6218 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2927 57),(R Z7455 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4544 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5546 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2388,Z6725,Z2388,Z2388⟩,⟨Z3335,(R Z7738 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z895,Z5106,Z895,Z895⟩,⟨(R u4 Z1836 4),(R Z5702 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2581,Z6980,Z2581,Z2581⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,(R Z5259 u87 87),Z1127,Z1127⟩,⟨Z2027,Z5821,Z2027,Z2027⟩,⟨(R u117 Z2783 117),Z7338,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4241 u87 87) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,Z5371,Z1340,Z1340⟩,⟨Z2228,(R Z6326 u16 16),Z2228,Z2228⟩,⟨(R u57 Z2952 57),Z7495,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,Z4624,Z645,Z645⟩,⟨(R u1 Z1666 1),Z5564,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u15 Z2416 15),(R (R Z6789 u16 16) u46 46),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩,⟨⟨(R u91 Z952 91),Z5141,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1885 53),Z5723,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2623,(R Z7031 u46 46),Z2623,Z2623⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3863,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1184 32),(R Z5278 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2058,(R Z5860 u124 124),Z2058,Z2058⟩,⟨(R u127 (R u117 Z2834 117) 127),(R Z7402 u16 16),(R u127 (R u117 Z2834 117) 127),(R u127 (R u117 Z2834 117) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1407 32),Z5397,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2264,(R Z6453 u30 30),Z2264,Z2264⟩,⟨(R Z3074 u64 64),(R Z7645 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4694,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1734,(R Z5653 u106 106),Z1734,Z1734⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6870 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3462⟩,⟨⟨(R u68 Z1006 68),(R Z5162 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1943,Z5748,Z1943,Z1943⟩,⟨Z2678,(R Z7091 u46 46),Z2678,Z2678⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33288 ok33288)
