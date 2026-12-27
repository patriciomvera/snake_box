import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 882786895388983316) (lf 90117)) (node (lf 1368103) (lf 1135006070465789980) (lf 936856480001851454) (lf 1368103)) (node (lf 12248998395249496195084) (lf 1035953265466703926) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958125) (lf 138001326260284) (lf 1958125) (lf 1958125))) (node (node (lf 1253521) (lf 3391869) (lf 8560226081394077073430) (lf 1253521)) (node (lf 8781442908838841073806) (lf 126455514972206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151123) (lf 9372081014206750490710) (lf 5839151123) (lf 5839151123)) (node (lf 974965) (lf 5903624713299868942348) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 15436128358) (lf 8560081971703559094304) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 131956831289446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 124809334865934) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 7969840193544191967244) (lf 2089211) (lf 2089211))) (node (node (lf 12550627467) (lf 1080976068271767559) (lf 7674692302657953431590) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 1008905279020384308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 1022418281220735008) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 8560226076996030562318) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3473755) (lf 1044956069761974292) (lf 1138823)) (node (lf 2751782949) (lf 1026922976333217820) (lf 990910679236673616) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 9371909862027747311674) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 15235514430) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 229381) (lf 990883187821690906) (lf 11476787339)) (node (lf 1466419) (lf 13690830902) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 8486529217773582450784) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 7674521151578461880332) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 981880385204600878) (lf 882793492458749984) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 963865983540707374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241098) (lf 1130517865612050452) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089087) (lf 990906276626694156) (lf 2089087) (lf 2089087))) (node (node (lf 10477894764999764770828) (lf 1135026961187028999) (lf 7674692308155511570480) (lf 10477894764999764770828)) (node (lf 12027736542807803314182) (lf 8855401024664405458996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798886) (lf 1022408385884373028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 7969687075554907602964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3359079) (lf 7969732112650693017622) (lf 1220741)) (node (lf 15637749925) (lf 1080981565829988380) (lf 15637749925) (lf 15637749925)) (node (lf 130855844003982) (lf 9372080998813587701818) (lf 130855844003982) (lf 130855844003982)) (node (lf 7584210991) (lf 124809335324742) (lf 7584210991) (lf 7584210991))) (node (node (lf 1215980696489771014) (lf 125351036682245) (lf 990899680496353306) (lf 1215980696489771014)) (node (lf 31339638579237) (lf 138550948364346) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 9372081028500401651824) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6493974566855176880140) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 1080962874132037637) (lf 8560226086891635212320) (lf 1253401)) (node (lf 68723570810909) (lf 8265060175009817395246) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 1022425977131155478) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 675618015739559950) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836503805968) (lf 1144040758250029158) (lf 936845485825196080) (lf 1297054836503805968)) (node (lf 5973286981) (lf 9372026952319524274228) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 137999849865254) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 738671706910261268) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598021) (lf 3482023) (lf 7969822184643240591382) (lf 598021)) (node (lf 837765199679471754) (lf 1135032458745249820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101206733) (lf 9372081008709192351820) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992432) (lf 14764761182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 12483338298) (lf 6494001599448057430048) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 139652339056726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1022431474018287628) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 6936768482219049484300) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 131950321729590) (lf 936838887815757860) (lf 12416393365)) (node (lf 12685090977) (lf 8855446057362144362542) (lf 12685090977) (lf 12685090977)) (node (lf 15101305041) (lf 1130506870898262042) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 747675607630135310) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 17046683676) (lf 8560226100085774745656) (lf 12013887651)) (node (lf 6107537483) (lf 1008923970718318646) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 138003474677808) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162431) (lf 792714904586289172) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 120956211675156) (lf 155655)) (node (lf 88858040197222780681601030) (lf 117653515976732) (lf 114355518177342) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 1144040757645852726) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 936852083230507068) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 3506557) (lf 6125039693076896153626) (lf 1646745)) (node (lf 1450033) (lf 12080037940) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 9298167939321234718810) (lf 1794259) (lf 1794259)) (node (lf 974931) (lf 6789068428839538032652) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 16912449541) (lf 7674674284960909033504) (lf 10134659219)) (node (lf 3825655849) (lf 139654083887216) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905540248) (lf 720657310883774484) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756268) (lf 882782497342472204) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 120409073868939) (lf 1144026463994478599) (lf 891803990382592038) (lf 120409073868939)) (node (lf 11953832472922519257092) (lf 8264979113515059462196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132933) (lf 1022424878290599968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 7305586274501646270484) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3244383) (lf 6125039690877872898070) (lf 1335435)) (node (lf 3288670245) (lf 963882476215304220) (lf 1044956073788506192) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 9298140900131284402234) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 127558583386174) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 98959536390149) (lf 828746997992718362) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 15301640246) (lf 3959873587) (lf 3959873587)) (node (lf 14564237461) (lf 9298194964217533874272) (lf 14564237461) (lf 14564237461)) (node (lf 2056403) (lf 8559964867118130970636) (lf 2056403) (lf 2056403))) (node (node (lf 10268876947) (lf 1080959575597105159) (lf 120957016981536) (lf 10268876947)) (node (lf 103916399648923) (lf 1035923578652377134) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020317460381850) (lf 137998642167828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544365527102) (lf 8560262104693537964044) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805797007) (lf 1035951066443415559) (lf 936845484885524528) (lf 10805797007)) (node (lf 127008023060679) (lf 8486484157588052852788) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 124805576114212) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162407) (lf 6125039689778361270292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3539303) (lf 7231871356900223533078) (lf 122887)) (node (lf 8560118009301034123428) (lf 1026940568519524380) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418185) (lf 8412697194487219961932) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1022435876628267088) (lf 16175194343) (lf 16175194343))) (node (node (lf 96216999387275) (lf 126452897726492) (lf 8560262112390119358490) (lf 96216999387275)) (node (lf 33538661720085) (lf 123158993305676) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1022399588180606988) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 7305631306099873546252) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 1144013270325116980) (lf 1044956070567280672) (lf 5972893719)) (node (lf 16980091067) (lf 8043744282121173909550) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145255452758) (lf 124809334931478) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3416479) (lf 990876589946519566) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455625232) (lf 11677319196) (lf 120958090985520) (lf 1297089471455625232)) (node (lf 7047159881) (lf 981886979388424246) (lf 7047159881) (lf 7047159881)) (node (lf 7584161893) (lf 1130517866820010022) (lf 7584161893) (lf 7584161893)) (node (lf 3178809) (lf 747678906165018644) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335897) (lf 3506547) (lf 990895282181341206) (lf 335897)) (node (lf 34637904994343) (lf 1144040757645852700) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948553) (lf 8855419057754612645974) (lf 16174948553) (lf 16174948553)) (node (lf 16175194321) (lf 127558583386206) (lf 16175194321) (lf 16175194321))) (node (node (lf 5436088337) (lf 13691314252) (lf 7674593220167616217120) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 131956025983066) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 124803965763596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 990888684440387596) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 963872583764852794) (lf 6936768496512700645414) (lf 14564139161)) (node (lf 1548449) (lf 8855464071760653877294) (lf 1548449) (lf 1548449)) (node (lf 123709622460577) (lf 1022425977399590938) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 747675609777618958) (lf 3162383) (lf 3162383))) (node (node (lf 10773348921001831055364) (lf 1080959575597105180) (lf 972880879511126076) (lf 10773348921001831055364)) (node (lf 13758980291) (lf 1144031961552699446) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 1022420481854636088) (lf 909421) (lf 909421)) (node (lf 3309887) (lf 7674674278363839266836) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3211609) (lf 882786897133862932) (lf 286731)) (node (lf 127005338443943) (lf 126450682740764) (lf 1044953867785797694) (lf 127005338443943)) (node (lf 130306155323589) (lf 8043699252721969889338) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 1130522266342981692) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 3408255) (lf 720660606935629850) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 119858847760436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 9298185953719744233562) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7674512144379207122956) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 17046741118) (lf 8560118000500578123808) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 7527082325669036064814) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 50033349713947) (lf 1022413882368851988) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347516) (lf 1044912086343729164) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477275) (lf 1080981567239487574) (lf 91265773846566) (lf 33537319477275)) (node (lf 15369543875) (lf 7896125296833490157620) (lf 15369543875) (lf 15369543875)) (node (lf 130307497435301) (lf 972865487086747680) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490077) (lf 8559964871516177481748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3408225) (lf 7231844335302459260950) (lf 1597603)) (node (lf 7046832169) (lf 1035940071326973980) (lf 7046832169) (lf 7046832169)) (node (lf 16040730823) (lf 9298167921729048674362) (lf 16040730823) (lf 16040730823)) (node (lf 16175177933) (lf 1022435875822960708) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 112159112134684) (lf 7969840201240773361690) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 17046683702) (lf 12550840499) (lf 12550840499)) (node (lf 16443482261) (lf 9298194966416557129828) (lf 16443482261) (lf 16443482261)) (node (lf 1728691) (lf 6789095450437302304780) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1144009971924451374) (lf 7969876233336327274528) (lf 1237015)) (node (lf 1126003273486450842) (lf 7896044228741662457902) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353243) (lf 1022405086409916438) (lf 16980353243) (lf 16980353243)) (node (lf 17114833121) (lf 5903624714399380570126) (lf 17114833121) (lf 17114833121))) (node (node (lf 87971266216078) (lf 1135030259721961479) (lf 1044931877553029168) (lf 87971266216078)) (node (lf 15503909063) (lf 8855446060660679245876) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394310) (lf 1022435873675477028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 720657308400746516) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3391851) (lf 990883187553255446) (lf 1171591)) (node (lf 3154468875) (lf 1144034160575987740) (lf 3154468875) (lf 3154468875)) (node (lf 62128917192777) (lf 8486511192379956658252) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958119) (lf 124808529166416) (lf 1958119) (lf 1958119))) (node (node (lf 1171595) (lf 139646432673799) (lf 6493992592248802672672) (lf 1171595)) (node (lf 103916265447603) (lf 138552156323916) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 1022408384273760268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040503) (lf 720652912501719052) (lf 1040503) (lf 1040503))) (node (node (lf 3825475609) (lf 119855693643830) (lf 8560081973902582349860) (lf 3825475609)) (node (lf 34638576148527) (lf 9298122879135705120814) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 1044959918186889238) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178761) (lf 720654009865863182) (lf 3178761) (lf 3178761))) (node (node (lf 1843361) (lf 13690830876) (lf 846777891324133432) (lf 1843361)) (node (lf 15638012103) (lf 1144016568389681206) (lf 15638012103) (lf 15638012103)) (node (lf 7584161833) (lf 124805710594086) (lf 7584161833) (lf 7584161833)) (node (lf 3359035) (lf 8560036929110215540756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3408249) (lf 120956345892886) (lf 1187975)) (node (lf 34637770743847) (lf 98967723868206) (lf 34637770743847) (lf 34637770743847)) (node (lf 132506252353741) (lf 9298167937122211463254) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177937) (lf 6493893502061884063756) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456911) (lf 15033171973) (lf 6789194540624220913696) (lf 11879456911)) (node (lf 34638441930791) (lf 126458870415456) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288983) (lf 1022408384407977998) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 7674674273965792755724) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 50029725442059) (lf 1080966172666970119) (lf 8560081975002093977638) (lf 50029725442059)) (node (lf 1450145) (lf 9298194936729743179822) (lf 1450145) (lf 1450145)) (node (lf 843875) (lf 124809334964250) (lf 843875) (lf 843875)) (node (lf 3293455) (lf 846754799432466446) (lf 3293455) (lf 3293455))) (node (node (lf 99517145063587) (lf 837768490630152220) (lf 7969930291925018607676) (lf 99517145063587)) (node (lf 1794251) (lf 1080983764853276726) (lf 1794251) (lf 1794251)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411)) (node (lf 3195205) (lf 8560117993903508357140) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 936830092662407188) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 918836583665713180) (lf 7969930296323065118788) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 9371864826031473524794) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 1044959920737026108) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 3539327) (lf 720660609083113498) (lf 10403029131)) (node (lf 16174686383) (lf 131953475846196) (lf 16174686383) (lf 16174686383)) (node (lf 14832836819) (lf 9371981937213971415130) (lf 14832836819) (lf 14832836819)) (node (lf 2007267) (lf 8559955859918876213260) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 95666571755566) (lf 7969840204539308245024) (lf 14161240211)) (node (lf 1531963) (lf 8855247898978539700270) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 137998641905684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980484285) (lf 7674737324360576057356) (lf 16980484285) (lf 16980484285))) (node (node (lf 18143888187405) (lf 1035947769988956250) (lf 6936804530807277813808) (lf 18143888187405)) (node (lf 15369609413) (lf 8855355988668131672116) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 138003474546720) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 6789095454835348815892) (lf 3277089) (lf 3277089)))) (node (node (node (lf 172037) (lf 3375461) (lf 720658410059857942) (lf 172037)) (node (lf 12416524455) (lf 981902372551442460) (lf 12416524455) (lf 12416524455)) (node (lf 16040648847) (lf 9371972912422530613306) (lf 16040648847) (lf 16040648847)) (node (lf 1135039063399366860) (lf 1044959921273897028) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 918813498284261508) (lf 119855827861532) (lf 972862187813453850) (lf 918813498284261508)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854691476) (lf 9372081021903331885156) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 958565) (lf 7969687071156861091852) (lf 958565) (lf 958565))) (node (node (lf 10256777044238889312262) (lf 1008905279020367877) (lf 8560181050895361425440) (lf 10256777044238889312262)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1022420479572934678) (lf 16980353229) (lf 16980353229)) (node (lf 2072817) (lf 6789068429939049660430) (lf 2072817) (lf 2072817))) (node (node (lf 10335993998) (lf 1080989263820882020) (lf 8560172052492199690288) (lf 10335993998)) (node (lf 5436416071) (lf 8855464075059188760628) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022413883576811558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 7969714097152671875092) (lf 3244337) (lf 3244337)))) (node (node (node (lf 57349) (lf 3375473) (lf 7674638250666331865110) (lf 57349)) (node (lf 12550791339) (lf 1135030259721961500) (lf 12550791339) (lf 12550791339)) (node (lf 12396716473473078755344) (lf 8855464088253328293964) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1958063) (lf 138003475005528) (lf 1958063) (lf 1958063))) (node (node (lf 1140973581) (lf 442373) (lf 7674584212968361459744) (lf 1140973581)) (node (lf 99517816152213) (lf 125358687682646) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1022420478901846028) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 8560027917512914272268) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 123154362794038) (lf 8560118002699601379364) (lf 10805780631)) (node (lf 1432179320012849198) (lf 8855419035764380090414) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1585320401457250336) (lf 1022413882771505178) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293449) (lf 990879888481452046) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 15301640220) (lf 7674728341350577111096) (lf 11476967587)) (node (lf 14564335817) (lf 1080976068271767606) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 1022425978875985968) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 7231916391796985692180) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3506553) (lf 891795195900248086) (lf 1187973)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855446076609772716176) (lf 9298194958719975735382) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145137) (lf 7969633027961332547596) (lf 16175145137) (lf 16175145137))) (node (node (lf 14026940557) (lf 15301910628) (lf 7674638256163890004000) (lf 14026940557)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 1022424877082640398) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 8560117989505461846028) (lf 1040507) (lf 1040507))) (node (node (lf 10404369013426366930962) (lf 1008918475777507404) (lf 990893084231794726) (lf 10404369013426366930962)) (node (lf 5570601027) (lf 9372080992216517935150) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 1044959918455324698) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 8560136005003482988558) (lf 3227925) (lf 3227925))) (node (node (lf 1026913085091496068) (lf 1008905279020367900) (lf 972880879913992252) (lf 1026913085091496068)) (node (lf 1679437) (lf 1035951066443415606) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 138003474743352) (lf 811083) (lf 811083)) (node (lf 3211591) (lf 7969840197942238478356) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 891794094777942036) (lf 155653)) (node (lf 56628003282983) (lf 1144013269854748700) (lf 972885277557686334) (lf 56628003282983)) (node (lf 12249124497688531386380) (lf 1135032458745249846) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 882808887701962812) (lf 1941731) (lf 1941731))) (node (node (lf 1384593) (lf 3416479) (lf 990910675344359446) (lf 1384593)) (node (lf 1071953480082866318) (lf 131953073193006) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 6107586627) (lf 8412724223781565628506) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 6051198665889813790732) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 16107217008) (lf 6936804522011184791584) (lf 1543675923)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 138003474399246) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056411) (lf 990895281510252556) (lf 2056411) (lf 2056411))) (node (node (lf 14698111115) (lf 1135019264605519877) (lf 990895283255083046) (lf 14698111115)) (node (lf 1613893) (lf 1144013269854765108) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1022420480244023328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 120955809284110) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1044916484390502420) (lf 1204359)) (node (lf 3288670247) (lf 1080966172666970140) (lf 972891875030270032) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 8265123232001670463546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 16846127166) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 1089564) (lf 792718200973688858) (lf 13624270987)) (node (lf 3691421747) (lf 14362001462) (lf 3691421747) (lf 3691421747)) (node (lf 16443482329) (lf 8855464099248444571744) (lf 16443482329) (lf 16443482329)) (node (lf 2023635) (lf 7969669056758351577100) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1008901980485435399) (lf 891800691847708704) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 981880382318624814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820241050) (lf 1022435872601735188) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14093884496544902529118) (lf 936825694615896076) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478020867438799962132) (lf 1144034160575987717) (lf 990895283926171696) (lf 10478020867438799962132)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 1022413883442593828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260709) (lf 990876590349172756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3408231) (lf 738672808569372694) (lf 1351813)) (node (lf 12416589993) (lf 1135024762163740700) (lf 12416589993) (lf 12416589993)) (node (lf 130855843971214) (lf 8265105227498765598796) (lf 130855843971214) (lf 130855843971214)) (node (lf 8523735143) (lf 124807858077766) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961448974183116652550) (lf 125351036682247) (lf 990900780007997466) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 139650460008506) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 124805710831654) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 6789122472035066576908) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 1080962875541815348) (lf 990910676015448096) (lf 1677910037)) (node (lf 1423205656064114740) (lf 8855355985369596788782) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 69825364451415) (lf 1022431474689376278) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195139) (lf 6125012664882062114830) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164750401552) (lf 1144046255673950320) (lf 8560226095687728234544) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 9372080995515052818484) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1022424878693253158) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 990882087907393556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3359091) (lf 990893083158052886) (lf 204817)) (node (lf 1433647) (lf 1144039658134208540) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 8265123247394833252438) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510795824) (lf 15235514462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 12483354682) (lf 6789149504627947126816) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 123159932829786) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068102) (lf 1022435872064864268) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986667575) (lf 792710504392294412) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 131948911968263) (lf 90166262218788) (lf 14563877013)) (node (lf 1548473) (lf 9298167915131978907694) (lf 1548473) (lf 1548473)) (node (lf 123709890896033) (lf 124804905025562) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260685) (lf 7305658328797149446158) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 95661135872028) (lf 972878680890736696) (lf 8338730055520019054755)) (node (lf 6107521091) (lf 1035945568885194806) (lf 6107521091) (lf 6107521091)) (node (lf 1049465172316979368) (lf 124806381682736) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211583) (lf 8560081965106489327636) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286727) (lf 3408215) (lf 81370169196564) (lf 286727)) (node (lf 88859811084653856798556166) (lf 119852807667740) (lf 1044949469739221054) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 1135039055815114806) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 1022431477239513148) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 3539325) (lf 6493974574551758274586) (lf 1646761)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728707) (lf 9371954915616207143002) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 6936642381429482881036) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 16912523388) (lf 7969822190140798730272) (lf 10403094675)) (node (lf 3825655833) (lf 139654889193596) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 1022405086275698708) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 936825693676224524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 981886983751221386) (lf 981902375437156438) (lf 936839987327385638) (lf 981886983751221386)) (node (lf 97926681079912863791333380) (lf 8855274923874838855732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 1022425977802244128) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326231) (lf 7674521155976508391444) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3277151) (lf 6493974572352735019030) (lf 1597579)) (node (lf 3825541157) (lf 981896874993221660) (lf 120960775340120) (lf 3825541157)) (node (lf 8707854109071898083468) (lf 9371927876426256826426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 1022425980218163268) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 98959536390151) (lf 990893083426488346) (lf 1155085)) (node (lf 3691405347) (lf 15435874358) (lf 3691405347) (lf 3691405347)) (node (lf 16443449493) (lf 9298240000213807661152) (lf 16443449493) (lf 16443449493)) (node (lf 2056371) (lf 5903651734897633214476) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 1144009971319816197) (lf 87967238963232) (lf 12147925139)) (node (lf 103916399583387) (lf 1080959575597170734) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 1044959918052671508) (lf 15101305051) (lf 15101305051)) (node (lf 115457101795695841518534718) (lf 120955675066380) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805764239) (lf 1035951068658057312) (lf 972874282441359408) (lf 10805764239)) (node (lf 14430036163) (lf 8855419039062914973748) (lf 14430036163) (lf 14430036163)) (node (lf 135805324288167) (lf 1022424878559035428) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211559) (lf 6493974571253223391252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3178857) (lf 7305658333195195957270) (lf 188423)) (node (lf 1400875) (lf 1035947767908483100) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 8486484170782192386124) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974511) (lf 1130522267685158992) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 131948911755271) (lf 120956614590490) (lf 11745239183)) (node (lf 93091568025198314593337380) (lf 125358016593996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1022401787203895308) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 7674566187574735667212) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 117653515976709) (lf 6936723459416915230756) (lf 2214797333)) (node (lf 139100906021045) (lf 8265105211006091182126) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 138003474464790) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 6125039686479826386958) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164750401552) (lf 12080021532) (lf 846777889176649784) (lf 10625756950164750401552)) (node (lf 13490512069) (lf 1008908577555300406) (lf 13490512069) (lf 13490512069)) (node (lf 7047258185) (lf 1022435873809694758) (lf 7047258185) (lf 7047258185)) (node (lf 3211577) (lf 7305658332095684329492) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598041) (lf 3539315) (lf 846759199626461206) (lf 598041)) (node (lf 26941189316623) (lf 1135039055815114780) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 8412724221582542372950) (lf 15101206673) (lf 15101206673)) (node (lf 16175194289) (lf 5460875833932270125068) (lf 16175194289) (lf 16175194289))) (node (node (lf 5436219409) (lf 14362386518) (lf 7969741125347505913888) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 138553095848026) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270018969750) (lf 1044959917515800588) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139654554501334) (lf 792710506539778060) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 7969822190145161576596) (lf 1008908577555300359) (lf 792724798043455526) (lf 7969822190145161576596)) (node (lf 12416589985) (lf 9298185929530488422446) (lf 12416589985) (lf 12416589985)) (node (lf 15101272225) (lf 1022431474957811738) (lf 15101272225) (lf 15101272225)) (node (lf 3211535) (lf 6936768483318561112078) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 1135002771930857500) (lf 120958896029756) (lf 88255274414891845003001860)) (node (lf 14698520779) (lf 1008926169741606966) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 1130506872911527992) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 7969822183543728963604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 8560172037099036901396) (lf 548875)) (node (lf 127005338427555) (lf 131948911968284) (lf 14764720190) (lf 127005338427555)) (node (lf 114912724033677) (lf 8265060181606887161914) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 124809335242812) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 3441023) (lf 7674566195271317061658) (lf 1812045835)) (node (lf 1369155862660448272) (lf 123157382692916) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134419) (lf 9371972930014716657754) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 7969660049559096819724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 17046683655) (lf 846764695037116448) (lf 12013723795)) (node (lf 12416622761) (lf 7896017207143898185774) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844703002698) (lf 1022418280415428628) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980549853) (lf 7969876222341210996748) (lf 16980549853) (lf 16980549853))) (node (node (lf 15944730714125) (lf 1080981565829988359) (lf 990910676418101286) (lf 15944730714125)) (node (lf 13758963909) (lf 8265060178308352278580) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041039229124) (lf 1022435873407041568) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 5903651739295679725588) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1080976068271767580) (lf 7046897705) (lf 7046897705)) (node (lf 14027382927) (lf 9371954898024021098554) (lf 14027382927) (lf 14027382927)) (node (lf 16980484325) (lf 124809335308356) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 112155286536199) (lf 990895282449776666) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 16443285653) (lf 9371981942711529554020) (lf 16443285653) (lf 16443285653)) (node (lf 9224480056518695862450) (lf 6936669403027247153164) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632912558071889926) (lf 918833288956182580) (lf 8560172043696106668064) (lf 10256632912558071889926)) (node (lf 1126003273486385306) (lf 8043618181331607306286) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053766861) (lf 1022408384944848918) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089213) (lf 6051198666989325418510) (lf 2089213) (lf 2089213))) (node (node (lf 10738679958) (lf 1144037459110920199) (lf 7674728336952530599984) (lf 10738679958)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 124809335046180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522863) (lf 7231844334202947633172) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3457387) (lf 747680007824130070) (lf 1237127)) (node (lf 3959775267) (lf 1026943867054456860) (lf 3959775267) (lf 3959775267)) (node (lf 12396716473473078755400) (lf 8855446073854818779212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 138002668699728) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 11678031918) (lf 6789140497428692369440) (lf 11745222795)) (node (lf 101716973740181) (lf 139651667968076) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1022413881831981068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 8560009903114404757516) (lf 974951) (lf 974951))) (node (node (lf 5972959257) (lf 123151745204229) (lf 828752495550857252) (lf 5972959257)) (node (lf 69823216705591) (lf 9371909855430677545006) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 1022405086678351898) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 7305631307199385174030) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 14362001436) (lf 936849882932035640) (lf 2617548835)) (node (lf 14027399365) (lf 981896874993221686) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 1044959919260631078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 6789194534027151147028) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3424633) (lf 7969876227838769135638) (lf 1253511)) (node (lf 34637770711055) (lf 11677384750) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579089) (lf 9371954913417183887446) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177905) (lf 6789041407241773760524) (lf 16175177905) (lf 16175177905))) (node (node (lf 14026940559) (lf 15033475168) (lf 6936768493214165762080) (lf 14026940559)) (node (lf 34638441930775) (lf 131956428636256) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973401625) (lf 1022413881966198798) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862825528) (lf 7969822179145682452492) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 50031738724379) (lf 963882479369502796) (lf 6936804525309719674918) (lf 50031738724379)) (node (lf 103366442483872) (lf 9371981913024715604014) (lf 103366442483872) (lf 103366442483872)) (node (lf 811075) (lf 138003474497562) (lf 811075) (lf 811075)) (node (lf 3326223) (lf 7674692289463813898254) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 918833285130780700) (lf 990906279847919676) (lf 125906229436579)) (node (lf 1663115) (lf 1135026961187029046) (lf 1663115) (lf 1663115)) (node (lf 1007727) (lf 1130517868027969592) (lf 1007727) (lf 1007727)) (node (lf 3227973) (lf 846758097967349780) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 8560226080294565445652) (lf 1138821)) (node (lf 1035923583082487942) (lf 963872580610506780) (lf 8560226106682844512324) (lf 1035923583082487942)) (node (lf 130306960629957) (lf 8043744288718243676218) (lf 130306960629957) (lf 130306960629957)) (node (lf 1663147) (lf 124807723647038) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 119855693643783) (lf 8560009910810986151962) (lf 11476770955)) (node (lf 16174686377) (lf 138550545711156) (lf 16174686377) (lf 16174686377)) (node (lf 14564352197) (lf 9298239996915272777818) (lf 14564352197) (lf 14564352197)) (node (lf 2007251) (lf 6124994649384040972300) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 963865983540641797) (lf 990895282852429856) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 9297969756748374245422) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022424877485293588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980353213) (lf 7969885229540465754124) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537319477269) (lf 1080983766262743130) (lf 7674674293757002055728) (lf 33537319477269)) (node (lf 8412634141899923931268) (lf 9371864822732938641460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 124805307940896) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 6936669407425293664276) (lf 3326241) (lf 3326241)))) (node (node (node (lf 303109) (lf 3391845) (lf 8560009908611962896406) (lf 303109)) (node (lf 15637749927) (lf 1008923970718318620) (lf 15637749927) (lf 15637749927)) (node (lf 130855844004038) (lf 9371981919621785370682) (lf 130855844004038) (lf 130855844004038)) (node (lf 1957999) (lf 1022431477910601798) (lf 1957999) (lf 1957999))) (node (node (lf 112159649513604) (lf 123151744991237) (lf 120956614328346) (lf 112159649513604)) (node (lf 837768498751226002) (lf 125356808634426) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1098997070428668052) (lf 9298240003512342544486) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 958517) (lf 990876589812301836) (lf 958517) (lf 958517))) (node (node (lf 14429659287) (lf 1008905279020367879) (lf 7969930276531855818784) (lf 14429659287)) (node (lf 33539064504349) (lf 9297996778346138517550) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520908) (lf 1130506870629826582) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072801) (lf 666610814337318926) (lf 2072801) (lf 2072801))) (node (node (lf 1318945) (lf 1080989262411497479) (lf 7674737344151785357360) (lf 1318945)) (node (lf 5973286983) (lf 8855473082258443518004) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022418281623388198) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 990879888884105236) (lf 3260721) (lf 3260721)))) (node (node (node (lf 139271) (lf 3408241) (lf 792716004097916950) (lf 139271)) (node (lf 11745452171) (lf 1144037459110920220) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078722576) (lf 9298194953222417596492) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 124809066037336) (lf 1974385) (lf 1974385))) (node (node (lf 2214731791) (lf 1089590) (lf 7969732118148251156512) (lf 2214731791)) (node (lf 103916265447573) (lf 126458199326806) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 124803965501452) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 6936723446222775697420) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 125353251864630) (lf 846766894060372004) (lf 12416393367)) (node (lf 1432213954964701238) (lf 9298140893534214635566) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1585320401054597152) (lf 1022418280818081818) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326217) (lf 8560009904213916385294) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 15435874332) (lf 7969876246530466807864) (lf 12013838499)) (node (lf 15638077641) (lf 1135019264605519926) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 1022431476434206768) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 7305703368091958116372) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3187075) (lf 7969930271034297679894) (lf 1253509)) (node (lf 131403384938639) (lf 119858445107246) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 990869992742436876) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 15301640199) (lf 7969786161343779700768) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 131956697071716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 1022425976594284558) (lf 15101272279) (lf 15101272279)) (node (lf 1007707) (lf 846753699920838668) (lf 1007707) (lf 1007707))) (node (node (lf 10404369013426366930954) (lf 1026932871938015237) (lf 828753597209968678) (lf 10404369013426366930954)) (node (lf 13356277955) (lf 837768490630168628) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022407286104293408) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 972855590743687182) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 1026919677798285340) (lf 120958896291900) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 1080987063388209206) (lf 44535388921925) (lf 44535388921925)) (node (lf 811051) (lf 138001058086968) (lf 811051) (lf 811051)) (node (lf 3227975) (lf 990895282047123476) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 936830091722735636) (lf 548869)) (node (lf 56628540153895) (lf 102258474139676) (lf 972891874627551294) (lf 56628540153895)) (node (lf 12249124496039062568972) (lf 1144039658134208566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056429) (lf 1022424880169648188) (lf 2056429) (lf 2056429))) (node (node (lf 1646737) (lf 3441021) (lf 120956346155030) (lf 1646737)) (node (lf 1071953480082833550) (lf 138550143057966) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107586579) (lf 8486511200076538052698) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 6124985642184786214924) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 16107044871) (lf 828750296527601696) (lf 1812111379)) (node (lf 31339772813353) (lf 139653412798566) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272265) (lf 1044959917650018318) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 846753702068322316) (lf 2056379) (lf 2056379))) (node (node (lf 14698373275) (lf 1135019265209892940) (lf 846767995719483430) (lf 14698373275)) (node (lf 55530236715075) (lf 7527109350565335220276) (lf 55530236715075) (lf 55530236715075)) (node (lf 107598678076773038304280612) (lf 124805307678752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 5903633724897170210836) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3539291) (lf 990876590483390486) (lf 1597575)) (node (lf 3825541159) (lf 1135009369000722460) (lf 8560262142076933308496) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 8412697184591615311930) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 6644547646) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 229383) (lf 990888685379911706) (lf 11476885643)) (node (lf 3959857203) (lf 14630469686) (lf 3959857203) (lf 3959857203)) (node (lf 14832836757) (lf 9371972933313251541088) (lf 14832836757) (lf 14832836757)) (node (lf 2023603) (lf 990874390789013516) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 1026916381478387758) (lf 936836688792502304) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 1008901980485500974) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820175514) (lf 124809334915092) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14093884496544902529086) (lf 8560226075896518934540) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478020865789331144716) (lf 1026943867054456837) (lf 846773493277622320) (lf 10478020865789331144716)) (node (lf 12027736550504451858438) (lf 9371909858729212428340) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 135805726957799) (lf 1022418281489170468) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309861) (lf 693635712783958036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3424615) (lf 6789149499130388987926) (lf 1613957)) (node (lf 15637815465) (lf 1144031961552699420) (lf 15637815465) (lf 15637815465)) (node (lf 130855441318030) (lf 9298122895628379537484) (lf 130855441318030) (lf 130855441318030)) (node (lf 7449927727) (lf 138001997611078) (lf 7449927727) (lf 7449927727))) (node (node (lf 1215997189231337478) (lf 125353386082332) (lf 990906277566218266) (lf 1215997189231337478)) (node (lf 33538930286613) (lf 117661435084876) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 1022395190134030348) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072821) (lf 6936696424625011425292) (lf 2072821) (lf 2072821))) (node (node (lf 2214797335) (lf 1080962874132037639) (lf 8560262115688654241824) (lf 2214797335)) (node (lf 1423205656064114716) (lf 9298077843139431333934) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1576312652513886294) (lf 1130517865746268182) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3227907) (lf 6789095451536813932558) (lf 3227907) (lf 3227907))) (node (node (lf 1297089471455658008) (lf 1144046255204073479) (lf 990910677089189936) (lf 1297089471455658008)) (node (lf 5973352521) (lf 918836583665713206) (lf 5973352521) (lf 5973352521)) (node (lf 7584161895) (lf 1022425978204897318) (lf 7584161895) (lf 7584161895)) (node (lf 3473719) (lf 6494001592850987663380) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335889) (lf 3391859) (lf 846759197478977558) (lf 335889)) (node (lf 26941189349415) (lf 1080990361923141660) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432081) (lf 8412697199984778100822) (lf 14027432081) (lf 14027432081)) (node (lf 13577312604388730732592) (lf 16846127198) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957261) (lf 13691297868) (lf 6936723457217891975200) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 125358956118106) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972895731106496662) (lf 124809334849548) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783975) (lf 7305703363693911605260) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 139647037456438) (lf 8560226089090658467876) (lf 12416458905)) (node (lf 12685025441) (lf 9371954891426951331886) (lf 12685025441) (lf 12685025441)) (node (lf 15101304993) (lf 137999044558874) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 7969741115451901263886) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 963865983540641820) (lf 882808885621538876) (lf 1351717)) (node (lf 6107521035) (lf 1080981565829988406) (lf 6107521035) (lf 6107521035)) (node (lf 1080992019110232232) (lf 138000521216048) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244351) (lf 6936804515414115024916) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 1044916484390240276) (lf 548871)) (node (lf 88859811120682653817520134) (lf 123151745204252) (lf 120960775290942) (lf 88859811120682653817520134)) (node (lf 121509793849485) (lf 1144046255204073526) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 1130517868296405052) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 6789122479731647971354) (lf 7379454317793767374980)) (node (lf 62125695688721) (lf 112162266251316) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728659) (lf 8486529214475047567450) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 666609714825691148) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 16912539772) (lf 990893083829141536) (lf 12013707411)) (node (lf 3825639465) (lf 810743594062610478) (lf 3825639465) (lf 3825639465)) (node (lf 52232909905947) (lf 1022407285298987028) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711436586065756220) (lf 120955674804236) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 18143888236565) (lf 1008923973335646294) (lf 972868784883220518) (lf 18143888236565)) (node (lf 13758931139) (lf 9297996781644673400884) (lf 13758931139) (lf 13758931139)) (node (lf 134705812644005) (lf 1022431475360464928) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 7969669061156398088212) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3318163) (lf 6789122477532624715798) (lf 1335443)) (node (lf 7046766629) (lf 1008918473160097820) (lf 127558113624158) (lf 7046766629)) (node (lf 14027415751) (lf 8412724206189379584058) (lf 14027415751) (lf 14027415751)) (node (lf 16175177957) (lf 1022431477776384068) (lf 16175177957) (lf 16175177957))) (node (node (lf 42333143965709) (lf 3624108037) (lf 846761396502233114) (lf 42333143965709)) (node (lf 3959840803) (lf 16107044918) (lf 3959840803) (lf 3959840803)) (node (lf 16443482309) (lf 9372026976508780085344) (lf 16443482309) (lf 16443482309)) (node (lf 1859795) (lf 6125012663782550487052) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 1144009971790233646) (lf 1044923081460006944) (lf 12147957909)) (node (lf 102816351084699) (lf 1135002771930923054) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977997) (lf 1022401787874983958) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114783983) (lf 1044956069225103372) (lf 17114783983) (lf 17114783983))) (node (node (lf 10403111055) (lf 1080987064797626464) (lf 120958090723376) (lf 10403111055)) (node (lf 15503777987) (lf 9371927873127721943092) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 1022425978070679588) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227943) (lf 6789122476433113088020) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3309929) (lf 7674593214670058078230) (lf 319495)) (node (lf 3154468899) (lf 1080983764853276700) (lf 3154468899) (lf 3154468899)) (node (lf 53331750395921) (lf 9371927886321861476428) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 124809335406672) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187983) (lf 131950455947292) (lf 1044956070164627482) (lf 1187983)) (node (lf 93091568025198314593337364) (lf 126457528238156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1022405085738827788) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007221) (lf 7969714092754625363980) (lf 2007221) (lf 2007221))) (node (node (lf 3825410069) (lf 117656670355510) (lf 747687702258040868) (lf 3825410069)) (node (lf 16980091061) (lf 8486466139891008454702) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018385) (lf 124804636852246) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 6493974567954688507918) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 442396) (lf 7674692312553558081592) (lf 1319065)) (node (lf 14027399367) (lf 1080966172666970166) (lf 14027399367) (lf 14027399367)) (node (lf 7047258153) (lf 124809335062566) (lf 7047258153) (lf 7047258153)) (node (lf 3227961) (lf 7674593213570546450452) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598057) (lf 3252619) (lf 936831191234363414) (lf 598057)) (node (lf 34637904994319) (lf 1144046255204073500) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948497) (lf 8486511197877514797142) (lf 16174948497) (lf 16174948497)) (node (lf 16175177961) (lf 5903597691702104670220) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956877) (lf 14630821978) (lf 990883188224344096) (lf 9731956877)) (node (lf 31339772796967) (lf 139652607492186) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 1022405085873045518) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852597305) (lf 6936804511016068513804) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269787) (lf 1026922978548154426) (lf 990888686185218086) (lf 1269787)) (node (lf 1515697) (lf 9371972905825460846638) (lf 1515697) (lf 1515697)) (node (lf 1013430876934635680) (lf 1130517866014703642) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244303) (lf 990888684574605326) (lf 3244303) (lf 3244303))) (node (node (lf 10773348927598900822020) (lf 1144009971319816220) (lf 103360401752124) (lf 10773348927598900822020)) (node (lf 13758980235) (lf 1026940568519524406) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 1022424879901212728) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 990893083023835156) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 7969930269934786052116) (lf 286739)) (node (lf 783718705347707014) (lf 138546787041308) (lf 127558113624126) (lf 783718705347707014)) (node (lf 130306960662733) (lf 8855355991966666555450) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859755) (lf 138003474776124) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 3473791) (lf 7969714100451206758426) (lf 1812062219)) (node (lf 11879702697) (lf 125356405981236) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 8855473103149164445786) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 990873291277369356) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 17046757502) (lf 7231970441589584003104) (lf 14161207443)) (node (lf 12416622745) (lf 8043591159733843034158) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844703002650) (lf 846758100450377748) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980549821) (lf 882782499087351820) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537051025429) (lf 1135024762768031830) (lf 972868785286086694) (lf 33537051025429)) (node (lf 125907840344261) (lf 8412634130898297126964) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 1130522264463933472) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 6125012668180596998164) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7969714098252183502870) (lf 1089541)) (node (lf 11342766245) (lf 1135019264605519900) (lf 11342766245) (lf 11342766245)) (node (lf 16040730767) (lf 8486529196882861523002) (lf 16040730767) (lf 16040730767)) (node (lf 15906676941) (lf 124807723860036) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797112474236461060) (lf 117656804573212) (lf 846761398649716762) (lf 9887797112474236461060)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 9298240002412830916708) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007157) (lf 693631312589963276) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 918833289090400308) (lf 7674737335355692335136) (lf 10256777027746147745798)) (node (lf 9224218816401005428890) (lf 8264979110216524578862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305037) (lf 1022413882503069718) (lf 15101305037) (lf 15101305037)) (node (lf 2089201) (lf 6124985643284297842702) (lf 2089201) (lf 2089201))) (node (node (lf 10738679950) (lf 1035953267547095140) (lf 990899681972748336) (lf 10738679950)) (node (lf 1646665) (lf 9371954894725486215220) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 124805576376356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178801) (lf 7305631310497920057364) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3539307) (lf 8560036930209727168534) (lf 1368199)) (node (lf 3959775243) (lf 1035951066443415580) (lf 3959775243) (lf 3959775243)) (node (lf 12396644407632368042000) (lf 9371954907919625748556) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2089199) (lf 1044959922079203408) (lf 2089199) (lf 2089199))) (node (node (lf 1433743) (lf 11678048302) (lf 6936714450018637217824) (lf 1433743)) (node (lf 103915996995749) (lf 119861129461846) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 1022418279878557708) (lf 119311441748167) (lf 119311441748167)) (node (lf 974935) (lf 7231862344203410636812) (lf 974935) (lf 974935))) (node (node (lf 5973155865) (lf 123154228576310) (lf 7674674287159932289060) (lf 5973155865)) (node (lf 69823216705583) (lf 8265123225404600696878) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457315920) (lf 1022407285701640218) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227913) (lf 7674566188674247294990) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 14630469660) (lf 120958627594296) (lf 2886000675)) (node (lf 14564270277) (lf 1008918473160097846) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 1022418282294476848) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440955) (lf 6936768486617095995412) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384583) (lf 3449251) (lf 882787996645490710) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 102266258800686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353737) (lf 8486529212276024311894) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 639588117061419020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715085) (lf 15033171975) (lf 792721499508572192) (lf 10805715085)) (node (lf 31339772698647) (lf 138553498501216) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 1022418280012775438) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 990893082486964236) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 50031738707987) (lf 981896877879017548) (lf 828753595062485030) (lf 50031738707987)) (node (lf 1597507) (lf 9298239972726016966702) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 124804905287706) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 990895281644470286) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 963869282075574300) (lf 936852082894962748) (lf 125906229469349)) (node (lf 14698504387) (lf 1144034160575987766) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 7231970434992514236436) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 972858889681436692) (lf 1204357)) (node (lf 1035923583015338118) (lf 981886979388424220) (lf 8560262135479863541828) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 8265105217603160948794) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023323630321834) (lf 138002668585022) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 125353386082309) (lf 990882088310046746) (lf 13624254603)) (node (lf 16174686353) (lf 139650057355316) (lf 16174686353) (lf 16174686353)) (node (lf 14564352149) (lf 9372026973210245202010) (lf 14564352149) (lf 14564352149)) (node (lf 2007219) (lf 6493929530858903093260) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 963865986695086126) (lf 846764697184600096) (lf 1220629)) (node (lf 33539064487963) (lf 9371756733043346669614) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733439131) (lf 1022425976996937748) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104127525053) (lf 990900779068473356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477261) (lf 1080983766396960858) (lf 8560118009296671146032) (lf 33537319477261)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 137999447474208) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 693635710636474388) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3424613) (lf 6936714444521079078934) (lf 565253)) (node (lf 11879653541) (lf 1026938369496236060) (lf 11879653541) (lf 11879653541)) (node (lf 114362766901390) (lf 9298239979323086733370) (lf 114362766901390) (lf 114362766901390)) (node (lf 7584211047) (lf 1130517868967493702) (lf 7584211047) (lf 7584211047))) (node (node (lf 112159850864772) (lf 123151744991239) (lf 84668704079898) (lf 112159850864772)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 9372026979807314968678) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566565) (lf 693631314737446924) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 1008905281637974068) (lf 990906277968871456) (lf 14429642899)) (node (lf 68723570860085) (lf 9371783754641110941742) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 137998776123414) (lf 53332690034775) (lf 53332690034775)) (node (lf 1974497) (lf 7969660050658608447502) (lf 1974497) (lf 1974497))) (node (node (lf 53328528777241) (lf 1135032459349426276) (lf 7969930285327948841008) (lf 53328528777241)) (node (lf 7047028807) (lf 9371981916323250487348) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1022420480646676518) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 720657310548230164) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204807) (lf 3441009) (lf 6936804516513626652694) (lf 204807)) (node (lf 12550758563) (lf 1035953265466703900) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461164236816) (lf 9371981929517390020684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 138003205570648) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 442375) (lf 990882088712699936) (lf 3288473615)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022424876948422668) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 747674508118507532) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 126452763508790) (lf 990895283120865316) (lf 14563877015)) (node (lf 1432213954964668462) (lf 9371927869829187059758) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123709890961617) (lf 1130504671874973722) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178765) (lf 738668408375377934) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 16107044892) (lf 7969930289725995352120) (lf 11476983971)) (node (lf 15638143177) (lf 1144026463994478646) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461640) (lf 1022435874480783408) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244349) (lf 7674638249566820237332) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384581) (lf 3219847) (lf 990906277297782806) (lf 1384581)) (node (lf 792729753094504590) (lf 123156980039726) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6107619411) (lf 9298239994716249522262) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 5534689831825006821388) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027202705) (lf 15301927012) (lf 990888685782564896) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 138553766936676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 1022431474152505358) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 7231970430594467725324) (lf 1007675) (lf 1007675))) (node (node (lf 12550627475) (lf 1026932874152804428) (lf 8560118003799113007142) (lf 12550627475)) (node (lf 13624713411) (lf 963869282075590708) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022408385615937568) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 120955809021966) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682161262724) (lf 1035926877187244060) (lf 1044956072446328892) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 1135030259721961526) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1044959920468590648) (lf 614443) (lf 614443)) (node (lf 3260743) (lf 846758100114833428) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 972858889278570516) (lf 90119)) (node (lf 56628540203047) (lf 112155286749212) (lf 120960238354494) (lf 56628540203047)) (node (lf 12249124497688531337228) (lf 1135033558256894006) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941707) (lf 1022425979681292348) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 3473789) (lf 1044917583902130198) (lf 1384601)) (node (lf 1071952929991475342) (lf 139649654702126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761491) (lf 8855446081551400173658) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 16107233392) (lf 7231952427191074488352) (lf 1812127763)) (node (lf 3825655861) (lf 138554572243056) (lf 3825655861) (lf 3825655861)) (node (lf 15101272217) (lf 1022401787740766228) (lf 15101272217) (lf 15101272217)) (node (lf 2072701) (lf 8560136003903971360780) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868947) (lf 1144026463994478597) (lf 882796790993633318) (lf 120409073868947)) (node (lf 55530505183301) (lf 8043618184630142189620) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 137999447212064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 6789077440436839301140) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3162463) (lf 6051252714582900473878) (lf 1204363)) (node (lf 7046766631) (lf 1144016568389681180) (lf 120960238469200) (lf 7046766631)) (node (lf 8707854109071898132620) (lf 8855419042361449857082) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 16845094974) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 1105948) (lf 8560081968405024210970) (lf 13624369291)) (node (lf 3557187603) (lf 15033172022) (lf 3557187603) (lf 3557187603)) (node (lf 16443449541) (lf 8855473106447699329120) (lf 16443449541) (lf 16443449541)) (node (lf 2056419) (lf 675616916227932172) (lf 2056419) (lf 2056419))) (node (node (lf 10182836931263069331460) (lf 1080959577006932014) (lf 972865486348337184) (lf 10182836931263069331460)) (node (lf 94905178124557991190806554) (lf 1026916379263418414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 124804502634516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902398014) (lf 990910674673270796) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805797015) (lf 1026943869269082208) (lf 8560136023695180660784) (lf 10805797015)) (node (lf 14430052551) (lf 8265123228703135580212) (lf 14430052551) (lf 14430052551)) (node (lf 131407277777095) (lf 1022420480512458788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326245) (lf 6051252713483388846100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3457383) (lf 6936723451720333836310) (lf 1105927)) (node (lf 15637881001) (lf 1008926169741606940) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 8265123241897275113548) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 1044959921408114758) (lf 8523735087) (lf 8523735087))) (node (node (lf 1215997189164187654) (lf 126450682527751) (lf 990910675612794906) (lf 1215997189164187654)) (node (lf 31339638464533) (lf 119860458373196) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1022398488668962828) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 720652910354235404) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 1080962875676033076) (lf 120957017243680) (lf 3825410071)) (node (lf 12685107381) (lf 9371864819434403758126) (lf 12685107381) (lf 12685107381)) (node (lf 1576329145255452762) (lf 1022435872735952918) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3293443) (lf 693632412101591054) (lf 3293443) (lf 3293443))) (node (node (lf 1297089471455658000) (lf 1144046255808168048) (lf 972874282844225584) (lf 1297089471455658000)) (node (lf 7047094345) (lf 963872580610506806) (lf 7047094345) (lf 7047094345)) (node (lf 7047274537) (lf 1022431475763118118) (lf 7047274537) (lf 7047274537)) (node (lf 3522871) (lf 6936723450620822208532) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3424627) (lf 7674692293861860409366) (lf 598033)) (node (lf 34637904994347) (lf 1135033558256893980) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206729) (lf 8486484176279750525014) (lf 15101206729) (lf 15101206729)) (node (lf 16175194345) (lf 127558584336488) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288604689) (lf 13690830855) (lf 747685503234785312) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 126458467762266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068054) (lf 138003474382860) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783959) (lf 7674638245168773726220) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 6789194543922755797030) (lf 14563942553)) (node (lf 1548465) (lf 8486529190285791756334) (lf 1548465) (lf 1548465)) (node (lf 15101272273) (lf 1022424877887946778) (lf 15101272273) (lf 15101272273)) (node (lf 3326221) (lf 990883187016384526) (lf 3326221) (lf 3326221))) (node (node (lf 10773132748219717271556) (lf 981880382318559260) (lf 936852081955291196) (lf 10773132748219717271556)) (node (lf 1679563) (lf 1135024762163740726) (lf 1679563) (lf 1679563)) (node (lf 1080992018976014504) (lf 1044959919931719728) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277119) (lf 828743699457835028) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3178841) (lf 7674728321559367811092) (lf 155659)) (node (lf 96218610196643) (lf 125351036895260) (lf 118753564753982) (lf 96218610196643)) (node (lf 121510062301381) (lf 1144052852273938486) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 1022435875286089788) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 3383707) (lf 6936696432321592819738) (lf 1138699)) (node (lf 1369121227842846736) (lf 117659824472116) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698602707) (lf 8855464095949909688410) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 7231790286609372577804) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 17046683653) (lf 828750298675085344) (lf 14161191059)) (node (lf 3825639449) (lf 6862999539014284247086) (lf 3825639449) (lf 3825639449)) (node (lf 52232909840411) (lf 1022408384810631188) (lf 52232909840411) (lf 52232909840411)) (node (lf 1711436586065690684) (lf 76972122685452) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 18143888236557) (lf 1026938371710943318) (lf 120957419634726) (lf 18143888236557)) (node (lf 125907840311491) (lf 9371783757939645825076) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1130517866417356832) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391773) (lf 990874391325884436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3375457) (lf 720658407912374294) (lf 1597587)) (node (lf 3825606697) (lf 1026932871938015260) (lf 3825606697) (lf 3825606697)) (node (lf 14027415695) (lf 8855446063959214129210) (lf 14027415695) (lf 14027415695)) (node (lf 16980517101) (lf 1130517868833275972) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 102258473926661) (lf 7674692296060883664922) (lf 9887580933094851559428)) (node (lf 3959840787) (lf 16912449590) (lf 3959840787) (lf 3959840787)) (node (lf 14832672917) (lf 9372081019704308629600) (lf 14832672917) (lf 14832672917)) (node (lf 1859763) (lf 6493947545257412608012) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1144009971319816199) (lf 7674728328156437577760) (lf 810731505810817156)) (node (lf 1126003273486450858) (lf 1144009971319881774) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832853197) (lf 1130488178931875862) (lf 14832853197) (lf 14832853197)) (node (lf 140204511772910) (lf 1044912086343991308) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 87971266216078) (lf 1135030259721961477) (lf 96763331985456) (lf 87971266216078)) (node (lf 127008023044291) (lf 8486511179185817124916) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1022431475628900388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 6936696429023057936404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3359083) (lf 7969741119849947774998) (lf 581639)) (node (lf 3959808043) (lf 1135026961187029020) (lf 3959808043) (lf 3959808043)) (node (lf 62127843418129) (lf 8412724216084984234060) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 138003474939984) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222795) (lf 139646432673797) (lf 6125057710773940551712) (lf 11745222795)) (node (lf 93091568007182266614972436) (lf 131955086458956) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641372183) (lf 1022407284762116108) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 990879888347234316) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 119852807667717) (lf 6789194542823244169252) (lf 5972893717)) (node (lf 138551150198964) (lf 8855401021365870575662) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690018337) (lf 137998776385558) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 6789122473134578204686) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 12482723868) (lf 990895284463042616) (lf 1319057)) (node (lf 14564270279) (lf 1135009369000722486) (lf 14564270279) (lf 14564270279)) (node (lf 7584161865) (lf 138003474595878) (lf 7584161865) (lf 7584161865)) (node (lf 3309881) (lf 990883187419037716) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 972859988790198294) (lf 79791760605869320014184452)) (node (lf 61027123601455) (lf 1144052852273938460) (lf 61027123601455) (lf 61027123601455)) (node (lf 132505178579145) (lf 8855446079352376918102) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 6124958620587021942796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715087) (lf 14630838362) (lf 8560036935707285307424) (lf 10805715087)) (node (lf 31339772796951) (lf 125359358771296) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 1022407284896333838) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 7231952416195958210572) (lf 7047159865) (lf 7047159865))) (node (node (lf 50029725442067) (lf 1080966172666970117) (lf 792724800190939174) (lf 50029725442067)) (node (lf 1515681) (lf 8855473078959908634670) (lf 1515681) (lf 1515681)) (node (lf 827491) (lf 1022435873004388378) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 792711606051405838) (lf 3260687) (lf 3260687))) (node (node (lf 10773348927599102173188) (lf 98959670804508) (lf 1044938474622795836) (lf 10773348927599102173188)) (node (lf 1663171) (lf 1035947767908483126) (lf 1663171) (lf 1663171)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971)) (node (lf 3178821) (lf 828743701605318676) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3293529) (lf 990906277163565076) (lf 548883)) (node (lf 8486285992611741450374) (lf 139646432886812) (lf 127550328913982) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 9298077849736501100602) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 138001326522428) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3506559) (lf 990879889286758426) (lf 9597722763)) (node (lf 11879702673) (lf 126455917625396) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 9298194960918998990938) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 666609716973174796) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 810743599364210734) (lf 7674692299359418548256) (lf 12013756563)) (node (lf 101716906541208) (lf 8264952088618760306734) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844702937114) (lf 1022420479438716948) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980484317) (lf 8560172032700990390284) (lf 16980484317) (lf 16980484317))) (node (node (lf 33537051025421) (lf 1026940570734198874) (lf 120957419896870) (lf 33537051025421)) (node (lf 15369576645) (lf 8486421107193269551156) (lf 15369576645) (lf 15369576645)) (node (lf 9003056068993060733092) (lf 124809335013408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 6493947549655459119124) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106501) (lf 3514795) (lf 990879889018322966) (lf 106501)) (node (lf 11879653543) (lf 1144026463994478620) (lf 11879653543) (lf 11879653543)) (node (lf 13624729743) (lf 8855464078357723643962) (lf 13624729743) (lf 13624729743)) (node (lf 16980484301) (lf 138001863393348) (lf 16980484301) (lf 16980484301))) (node (node (lf 79174300680324) (lf 119852807454725) (lf 936833390257618970) (lf 79174300680324)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 990910679371776148) (lf 9372026978707803340900) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1024117) (lf 7674539165976971395084) (lf 1024117) (lf 1024117))) (node (node (lf 84023517546404981246148614) (lf 963869285229969460) (lf 990900780410650656) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 8412553062806469427246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980386013) (lf 1022418280549646358) (lf 16980386013) (lf 16980386013)) (node (lf 2089185) (lf 6493920524759159963662) (lf 2089185) (lf 2089185))) (node (node (lf 10738647182) (lf 1035953267681312868) (lf 882802290296651824) (lf 10738647182)) (node (lf 4899528773) (lf 8486529193584326639668) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1044959919126413348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 7674566191972782178324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3285391) (lf 6936768487716607623190) (lf 1630343)) (node (lf 11745452195) (lf 1080987063388209180) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226405969936) (lf 8486529206778466173004) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718383) (lf 124809335472216) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 12080685108) (lf 738678303980027936) (lf 1187857)) (node (lf 103915996995733) (lf 123159664394326) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 846753702403866636) (lf 119311441748119) (lf 119311441748119)) (node (lf 974903) (lf 990882087370522636) (lf 974903) (lf 974903))) (node (node (lf 10268893333) (lf 123151745204231) (lf 990893084097576996) (lf 10268893333)) (node (lf 69823216672815) (lf 8486484154289517969454) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 1022408385213284378) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260681) (lf 7969714093854136991758) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 15033171996) (lf 101161378496568) (lf 11208532131)) (node (lf 15638012101) (lf 1035940071326974006) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1022424879364341808) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473723) (lf 792714902438805524) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3473785) (lf 990900779739562006) (lf 1646727)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 9371972927815693402198) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 7674485122781442850828) (lf 16175145169) (lf 16175145169))) (node (node (lf 11879456909) (lf 15033491552) (lf 7231916398394055458848) (lf 11879456909)) (node (lf 34638307680279) (lf 139653010145376) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288921) (lf 124804099719182) (lf 6510288921) (lf 6510288921)) (node (lf 1024123) (lf 828739303558807564) (lf 1024123) (lf 1024123))) (node (node (lf 50031738707979) (lf 981896874993221639) (lf 7674674288259443916838) (lf 50031738707979)) (node (lf 4765294659) (lf 9372026949020989390894) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 137999044821018) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 846754801579950094) (lf 3195157) (lf 3195157))) (node (node (lf 810740302977712260) (lf 981883680853491740) (lf 990910677894496316) (lf 810740302977712260)) (node (lf 14698504331) (lf 1026943867054456886) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 124809335210040) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 7674692292762348781588) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 120956211937300) (lf 1597573)) (node (lf 1384489) (lf 1008908577555300380) (lf 120959567380550) (lf 1384489)) (node (lf 130306960629901) (lf 8855401027962940342330) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 138003205521470) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 126452897726469) (lf 747682204699901978) (lf 10403045515)) (node (lf 1080961229026295952) (lf 12482723894) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832787653) (lf 9372081016405773746266) (lf 14832787653) (lf 14832787653)) (node (lf 2056439) (lf 7305586270103599759372) (lf 2056439) (lf 2056439))) (node (node (lf 29139004465171) (lf 963865983540641799) (lf 8560136014899087638560) (lf 29139004465171)) (node (lf 94905178124558541550665770) (lf 918829986595913774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 1022431474555158548) (lf 121510733373595) (lf 121510733373595)) (node (lf 9335178535360133824700) (lf 7969930265536739541004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 1135026961187028997) (lf 846773491130138672) (lf 33537050976269)) (node (lf 12027664485213765386246) (lf 8486466143189543338036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798918) (lf 1044959918857977888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 7674539170375017906196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3457381) (lf 7674584207470803320854) (lf 1155205)) (node (lf 12416524453) (lf 1035945568885194780) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074081079438) (lf 9372026955618059157562) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523751535) (lf 1022435875957178438) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 123154362794012) (lf 1044919782925123610) (lf 1171471)) (node (lf 33538930286643) (lf 131953878499386) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269854576788) (lf 9372081023002843512934) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566517) (lf 6125039685380314759180) (lf 8389566517) (lf 8389566517))) (node (node (lf 963853893275631750) (lf 1026919680013271092) (lf 936836689732173856) (lf 963853893275631750)) (node (lf 68723570860061) (lf 8043699246124900122670) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 1022424877619511318) (lf 69825498701915) (lf 69825498701915)) (node (lf 139654890127584) (lf 990873291411587086) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 53328528777233) (lf 1144040758115811430) (lf 990906279042613296) (lf 53328528777233)) (node (lf 5436416069) (lf 9298239976024551850036) (lf 5436416069) (lf 5436416069)) (node (lf 7047274597) (lf 124805710331942) (lf 7047274597) (lf 7047274597)) (node (lf 3424565) (lf 8560009907512451268628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598023) (lf 3457393) (lf 7674674279463350894614) (lf 598023)) (node (lf 12550758539) (lf 1080989262411497500) (lf 12550758539) (lf 12550758539)) (node (lf 14027432137) (lf 9372026965513663807564) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992464) (lf 1044959922616074328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 1105974) (lf 8560027928508030550048) (lf 5435957263)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 990883186882166796) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 126450682740743) (lf 846766896207855652) (lf 10805780629)) (node (lf 12685090993) (lf 8486511175887282241582) (lf 12685090993) (lf 12685090993)) (node (lf 15101305049) (lf 1022420479841370138) (lf 15101305049) (lf 15101305049)) (node (lf 3195149) (lf 6936723447322287325198) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 16912449564) (lf 936849883871707192) (lf 12013854883)) (node (lf 1663051) (lf 981902372551442486) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 124809335144496) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309885) (lf 990888684977258516) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646725) (lf 3375485) (lf 936831192174034966) (lf 1646725)) (node (lf 1071953480082866342) (lf 125356003328046) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5839151171) (lf 9372026971011221946454) (lf 5839151171) (lf 5839151171)) (node (lf 8892402629997261095088) (lf 5682263784414951669772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 15435874309) (lf 792721501656055840) (lf 7674638256168252850316)) (node (lf 93696104703966975552176150) (lf 139653278580836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384921) (lf 1022435872199081998) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 7674692288364302270476) (lf 2072827) (lf 2072827))) (node (node (lf 14698111123) (lf 1035940073407561804) (lf 846767993571999782) (lf 14698111123)) (node (lf 14161600707) (lf 981883680853508148) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1022413883174158368) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 78071634313230) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682362613892) (lf 1080962874132037660) (lf 891820483057057854) (lf 1026919682362613892)) (node (lf 12249124497688531386436) (lf 1144037459110920246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133264657432618) (lf 124807186726972) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293511) (lf 8560136008302017871892) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x400489081991e113ace3e88ec50326423a3e8c18d03323aca388c7110fa14dee26a86b2a6f31bf41278351063d4dde1108dd2a6c74d8c037537580de4d8c05a483f8c9216ca3b4c861107d0306024887b0ed203029b9c04901814dc6321859e8eab21b43aa806e8f37201c0e187eb0f354ce699c806ea68301bc9a081e6a6df1af4313856f05ce0b940f283390b0a1c2c9b6c83d10ea22129b5c4db036d4da6407878190f61e02432c88310ca1a4a9b3c1c3269f4d3c3c2477790fa1dda9b2ca9d067a2b0a9b1c75f0ea54d863cb81caa6bf1ef44168770a6bb040c09a535b8f9a1ee2644ccaf1912150c63853598766111223bc47701194d5e1ab8b3aa68f2f3c9a38c0ea6ab224c3e1c8750f854d4e360886790ea219c349481390da204a9a8c87b0ed14d3e4368796a69b211c3eb534b86a2303a3afc87d0ebd4d261a9934786aa2cb29a2c0fb011935860b98d60a68714fc63253418f3e1d4a99fd2470f811d5e037875710294cf6037845d26734ce43aa533b90264ce64368804a66f014414347a190da1e8299ac0f301194cce0b4808ca6630a7414d808ca65f193414144bf8452079a25bc4b70d3612fa996c7030caa0fc439786a30a414cae1bf837b09694ca615c82b707d94c9e3ed87ed104920d637e835310694c9612981e6901b21d440645df8912177a938c6fd02e649c2960c7ed0fb5211e4308846911b1bf41a992c08e4b22343e886f90e4a1a2c18f5323a4ce21fa990c47d0a7a144a98fc6d90c861c8a98ec3f10c394b7e38492dea637196430e531988c610fa98bc3e708414c561eb808ca4670fac244852f0a4d48c63829231066a48cc15b82b925c94c4e3cc93118eae01ba918c7050c36097412f92308f9b21b43e6530f91221c8a986c2410bc91f3e41687ce89a711f4269530189f64c02985c5ad0bc54b8e3a78722a2f7081c8bd52c38c7e1c8a429c8530bfd2206326827e903b1c1435882b705724b8c29447498e9222023a7c6fb111a22443a7874910fe207496185ed0e1d4b4e37d83e10c564b4a984c70504b20cca983c2590c394c1606a8440a6070e64210481b8df61c2440d92dea603121c27352b78d3a1ac425c481b90361c8c3a78681256d4bfe447881aa5bf1bec28b85150bea4b7a394c6f90e5149663829258906b1b7439347098dee2234448874f0e9221fc40e87088e971d2c41a47098a2e14542f686830e114bf6390873ea5f71b1425c52f986060a241b952f78916123401943378e0a0cda97ac7050e5d13ae382818525b5139627586a309c94bce32386f90dba0d5c39252f187e60fbc01952ef8df21c243d992ed8df21b6432187248b4715c42d152eb8af219441d886e90b714ba611d82350b29085e2bc857d042d213e2ff887f111e213a411c74b10454b9e441881ca5cb0fdc971c3f500650fb61f683e900654986930881ca5c3211444952df8d121c8a96ec57b0afa00ca96dc48f0a51200e4308802a5b3198496bc8811106216a96ad23710b14b4e4488749103a22343a7887f0e121a0c28952d18c7e4b3e37c8724a59b18d430e52cb8aee1b0c3198594a593077c10e52c781aa4b1612c82828f674acc446474d8e9a1eca422c8751089214642885fea5871bec28986830e194b06154831ea57f093c1548326a57b188c95dc6f70e111c8e37c8722a573111c32f52b790fe1c2295ac81b2567223c43f47b190c21ec2958c7b110c22252957c2150ca60862956c055042a194c93a475790ae1d5a175c043046a075c0fd42e185c21a7417552ab8eee21f43ca417b891e148a0bcc17b001e05e2954c0e10381043e087810d0d654a9e158832e816f193405e80b70c62027412d861ca54b1a9435884e2a5474a8c878823322014a8e1178231222145169519145078e44ea951c3c9078a4502950c04102c20232942c5ad07a24a1294fc1d703f14a7636682e4a537448c1de912ca5274a4c89983bf22814a6631a86310bc14a5e6c583b91b194a560ee8260a5270f1c1e1912ea52319441f3861ca50b0154942528f80aa08e4046528d821604ba945c22f06214a260858161025d4a1e1f5861ca50b086401883b2a50719dc23c528180ae0f44046527f8af21c0437286b2a4fb042c16e812ea4f70f6c33b85e4a4f300fc05b479f90fa1e7a93ac23524e949de008800103cd49d602a81d7043149ce0098007000201bc1cf87510fef21ec3fb47118e9e21fc3885271864a1a4428c526fa4de1c4443f874f0fa2218c18f85fb0d2549be2f585ef0d260c7c43388750fa949b6244852b24a31c0c928526b8cb21112934c17f030600ca933c88f0fa1499637c82a90dba0c9c9248724a4c7495c2aa52618e922242926c7030912493292fc0d5037148be9178528a3cf0eac01951e5a3ca3bec1fe91e6a4bb035414147d38df21f4c3ec87490e96224441187230bea145a92dc2b105d1164e2bb8592a4b30cc4199869d0c121c7a92bd237105d49561c78032a4a71c0c247925187e21482927c703091e49361f88528a49715dc1cc8598a4932244923c8830fa54916152831ea4870f5c2f252418df2206c40e874f0e9221fc44887090bd21c8a91fc3070de921464418850a47b1adc315870aa4770aa41925239856e086291bc88f111948d6362871ea467149c3588334a463149c917c495092e00ca2efc5310a4117762ee808b0bbd) (ReplayFast.packedGroup 6 0xc1c5e05431a5c24e02a17c6e90b6550b62b886e110cd50ae1588330a8531c24393542784be0ccaa12c25927ed508e1a094218d7e1c32a0fc75910fd50763468852a6274c4c0e0541b8d6e4dc2a0cc2a906412efea0c8bbf067630f2a0cc341067e2e2aa0bc23904355056042839aa82712e425b86c90735504624384b8a81f0e3425a540d810211e2a05c2b105c950263bb8750a80f0ac43595405878e08cc22bd33908ad500e36886b727dd500631386bd25754ffe12e825f25ed4ff604d92788a5b0fac29653fb876210ea9fcc8310aad4fde1a392a6a7df490428985ed0bea4fba418c831105e1d2491b92bb0bd21c8a9fad2370a2617d439153f380520aea9f8c8230a294fbe39193ed91221d2495d53eb89de1bc29f4c48909694f9e3d9870aa7cb194c2d853e38e164c8c19053e1890e12d2064c25b01920a0a9efc23b04294f769738512a7b70d0438553d987121fac03753d78de24f56404886e872b18d41ca8592a7a7096414353d186060b8a3adc8230eb54ebe31993aea79f1d2443853cd82d214229e5c6b90b7e1bca9e4c2470bc94f1e141828504ae08629e2c7bd0ea505860b0812ea787096419753c18aee0e6425d93bf821e04ba9dec0e727771d4c9dcc7bd05214ede95a870aa76b04dc9d9c7810e8d4ec63648592a75f1b0c2c953ad8a6a0e6424384fb0d9212d2981c46107ce18d429a9302a75718d498153a988c20f9c21d53a7852e0a5404653a587c2215a9cbc52f26eb122429053718c564aea9b7c6350d920e642c95325849e4c929aec6b70c564c849acd2b525754c9619f870b26460c8a990c47d257f0f84289452d8a5a1482959c2450bc149f63a987bd052549c627886f0a4df09142f2443d8c1e10f2932c37b076548ee4288842a45f1d043a35089806e4dd2447c6f726dd220e37b926e90fb00849ac487b87c249c205bc03f016d21d6381922e90e70d4c932486d8ae24e5a3e8c19b0fa121ae37e908890d3012c9ae48638ae24dc2430c6f92565217e01d932490af1bec99044bf807612fa42ac351257d21060b0927c86471bf419145838ade160a090c0390241167e2b8859e83db00ec0f641e9807607a20f5c03b03d5079e01d81e6871700f41c54389807a0e22059c037016502be01b80ae816300dc05840b5806e02d209bc04b026d04d602581348273012c09c4133809604ca092c0390249030e02480c2818f012406340c580920312105c04d04150836026820c8413013410441278072049a0f7c03b03dd048e01c812290771bf491d43a1809e0e821d1c04f07450e7e027839e874b013c1d247278df21c9a2d0c5710b411e3e441878e906f220c41d4759911e1d62404c88f10811ff644788088f47215c3d1476390ae1d8a3ddc8570f751dbe42b876e8ff7215c3fe474590da1d123f9c86d0fe51eb643687ac8f0b21b43c2477990da1de23f6c86d0ff51f1e3f687c68f2320dc3c8485390c2214a426c86110bd20f643a88728f7f21d43df47f590ea20f23f5c7eb0fe920663f58818900f1fac40348018fd62002416c82d10991fa641687e88fbf20b43ef47bd905a1ef23d7c82d0f5d1e9641687a48e8721f43a147f190fa1fc23c6c87d0f191d0643d8740904f21ec41347e190f61f823d4c87b0f511a4e43586928eb721a4349475990c61a4a2ffc8550bfd01be3ad806e8ea71d6403747518ea601ba3a3c75100dd00663a380188e8b1d1400c47438e8600623edc7db0fda2264395431f8dfa0c7a193c6fd064d0c8637e8320864b1bf4192470f8dee1c3a91ec6f724791cae37c872a8a2f1bec28b451b8df6146a289c6fb0a25145637d85148a331bec28c45858ade16122c3c56f0b0d4e2e2bd938a907f15e441f538788c64e1a964c05525914ab611a92aca55f015495753a381ee49e291ac6ff24694ba62bb92e8a58f196496352db8e064b6a0bdc70302f54a9e38292a6a53f08d494f528980824a22942c23b25094a36020928ca4f7091c93d53a1813249e210ac0550429086602a8218843b015410e43b380ae0eca397c7010e5d086e02a821a83f3010c0fc523980aa48e2292c7030a49148e38185228a531c0c29445218e061482293c7030a4d177e38185de817700fc05d41e38afa078a1c0c57b070104be020812e8b7315e42dc413f80a604fa05cc03f017102f601f80bc8b2b15dc2ca45978aee165a2dbc5790b6d16d62bc85b48b6715e42d945b18af216c20fbc04303ed07fe02181fe83f7010c0fd41fd808607f21cdc04507350cbe382832e86631c1419843338e0a0cca19ac705066916662bb85988e3f1bfc38f53938dee4e4a919c7032465085e02a82168e831d0400c40a3814618721bfc3b30af60dfc359539f8d66046c9cc539d8c2a097c12e86b3273712442498032a733185430980a925b94e5e32185a0a72b014402a8280a7271bec37c8c9ea6b300ac1f99358a723121c25d538f9e1a40240cc9128a71b0fcc06880a8a7170f3c1ea8380a71306340cc8ebaa70f192c9c2c3e708814e0e80f81991e551c4637b8710907348dc41c53818ae2191437082070b411c9637b8724a6ff1af4313870b8dee1c2a9bec1931aa549168458fab03263b02386c6f70e19422612792449d7f422475f81931f514ace23e85430a291c9638592b30e49423e2a18722a0034034788819922593c26020803f008a)) (q (ReplayFast.packedGroup 6 0x19ec940803f1b0e10c4219842d293610a430492990b5a0a1c14f4d878d1e44841e1912d003e43d41df91250cf6525489383b500c3159c23c401fa92a449c00f806089ab045c04c83290315007ea4a9127295e007c7639495224e11c41da8d851b0e52742098419293e10c4219938708c2142426c872f0e7e142491a86c5069a13549df84bca93b007c7638f5181f202f2784c0f9082602f23d5c7790ed912fe89283bf29850e1e08b86b2803f5254893801f295501ae0818122803f5254893801f094644a200fd495224e007c030d123076e527200fc061292a449c23883b5003e1a8c2d484d924ca14242af84bc803f007c86b824108e2010c9409495224e0ed46c28d87097e1a3c89083bf224a03cc7a883870f561acc035826304d6085487347ab89aa11ac284406b857a01847d8801f21ae01ac16a9113033e528c09387790f7112fe00f90d7048207dc1c3c01f21ae52548938d851b0e076c359849922510e1611a821480db163c2f3401f803e3ec4030d495297a449a00fd495224e44a400f84a12241007e1db83bf22464494a5387ab298a52c4894801f21ce074c033806100be01b4048826b298212fc0f4811f070a0e1c3a287610165007ea4a912708e20ed402a823b011a007c78483b7077e448c89285ad0766130426d8433205e52847a8476580d6019c03681e70f4a1df43b294b78242003c05754b1802252c489183b729850046035806700220054a5b54b18f565314238805729624c54890806b29921deca5d54c980ce01b43b187a3016a0e1c0f454b180d601b411d824721ce44140e982c7024e52c40f354c789b604fa3d5c7ab298b44b41e194c38d1e44823d5c08303ca525489383b50d1e44841db83bf224644940798f510f56530ca60826b21ce44a42d684a3297e166433785e4a98744841df9125076e448c04181e500da0ed40f481d321ce16b4a5f85e50d9219bc2cc47ab8d1e44841df912501e63d441db9123076a15fc1c394bf0b3616b487381d30f555306033879d26a25292a5fc08308da1782a5ec4a5225152ee09382bd058e0c5c88254b98b5a1792347d4950d1e449aa5bc0af28d2048aa4ad4950776448c1e29125296b10cc0db54958776448c1e29125292a529e2198f50a92b0f0489083c5224a44a420794a7011e0244a4a8ec6a94f529c3b6806726e5529e1e4912d078244841dd912306f60ed41e291252252103c1cd858f21ae15fc03687790f42529c2d690e72967074c0f454a7a2520f0489083b50776448c1bd83c5224a103c2578fb1079244b41cd8589095a127c022805700d636146c39265085a1384218861d0d66044c0f08033013602947639091253704140c9812290571dbc41547ab80ce01b41358091041602cc3af87aa88e34a6c89383c122420f1489283b501020f2489683bb22460dec23894a72536449c1e09121076a0f1489283c9225a021ca59846307321782a59d29b224e0f1489283b508e20f2489680812505529ea5384790baa0e6a2c5c099017111c694d912707824484238849f225111c694d9127078a44941dd9123076a0f2489683c1224252cc043847109724a6c89383c50ac24492238c37b0b160e6c23885e6a9674a6c89383c1224212bc89454b18f4a1df294dd29b295f44941df949ca95b02449b980b10ed71d7c3b5529ba53652ae89683c3293b1a3c890529b8a0e13fc0b18fb102d244140ae902f010201cc03d8087076a36146c3867708f217942f383e70ca218d41cc86c90b321874890929b03b20edc7a891232936527425e808f25ed52a609094710269529e2079128a5370ed4231843322464a6c1db85e70b1e4482a52c0910185528e033806d051d5286035806710d21e1c3b79373011e024476380b9293f105c20e9125077e4482a4dc3b50aba105c2078ec722420edc89184331ea20244a4d808702ba05a40b1902f220a3ec4a4e83b10bc9526e7a883b529361422a4ec06b00ce040c9b9876d0f0a04cc17a928521cd526e048806b00ce130426d902f26e61db43c28869094a3ec2347c4a122511a1e343868f29334b3ca4bd249063d525607c80b8a8f70fc429451e7a73651ec271813d23cd524e11e81faa5b34b6495d546fa5e251baa48c23f03f150a629f9428a62b011498a548f907a1bcaa01c5432805523636a84f10a7a13428f8d1f923e2154488c548b8d9a4bdc25d54898a82150c64154878bd24b3aa42c6d70daa2f9aa41c75910dd116604a937288a7114c0338458a9030f1472a547f9c7e372c2ce8e5ea8fb350c2648e50a8f74e6c27352e18db24bb49708862a8f3046c019526587964992a3bc83d11254d0e0e981e698ef34ac1648db698d731dc9a18c6aa8eb1ecc387547381ea02f2a38c7770f0551be328861ca8db03b405e546b8d6e1c32a34c7630ef5519e1f08404a8cb1b44393539da73a0cbaa31c89711121ca439385e90d024aeaa30c6cd0d65517e32886e9076216c2a2ec3dd0bcd516e1518866a8b30cf443554578da6219aa2ac5ef0e152b3e3158acea8a7189c57d545185624e74953544f86521acaa26d2f10c39512e95d87b30e4d512637486b2a88f11841f393fb8ca24feaa22c6cb0b25510e2fc8512a88318ac629543f8caa1cbaa1ec097006550ee32b872ea873191c5b754378d6e4aea9edc6bf27b54ede31593b6a86b1afc92092dea867) (q (ReplayFast.packedGroup 6 0x57fe24384ecabfb00fc07a808c886b10bc21a861c80c30f6403047f1876e0ddc1cf83890fe21fe221bc43708721872afdc105058e0482a5cc087011252e25dcc225177101b61eb806cabf30134afbc7532beb1f3c188420d8f5e0832af9c22b05e60c42af8c22103a607aaaf7d471024557b63fd9311000a0e7a73fc0e72a951f463e88e7f03223a2a6afcd5f033a064466555eb89963542ae5cd6b0322572aaf4ce5f0a9e39a2af3c09f25b935ae6b785531ad5579670c81911af1345e68b8da51bd20b246894cfd81b633f2af1c65d1b195786162814d0241577e0a195c5820604ca5dcc2f106212ede2bb8579176e17145dc55c1ab8238e41df8e54a6ef57149bb8db6abbb00540f355db85924d0aaecc6790bb9575e0a9814b1a455756988877b0245574e3ca81c09abf357c0c78cd8a97b1d54a5e55d1812602baa49c5770afa524aae7c0eb01ba33f2ae6c5390735345eae68d1705863432ae6c2c5058e369aae5ce0b0aa6383aae4c5790aee1ce42ee55c7882e02e2ae2c22d044e3682ae1c03d007636aaae0c3c7078638b2adfc1d3268156f6ade819b0322341aadecd17031a357a3eec7790fb956ee07080e919c152de3aa87510ec21ddca5b55b1ab6233640cc8d16ab63066cad855b9ab1a35e2adbc60b0c2610eaadac2dd2acd56ce72a85531cbd56c60ce8cc6ab5f56bc6f382231ba556be11882271b7156b672d8d931b3615346c64e5b9cb639242a78e509cb7154c2a88e5aab57348c2a98d1eab5336240c68d66ab4f19746ef54ed8c4253b2ac6c5770af25632ad2c1450296351caa88d22ab4705242649369826a4da427c558dab1a29762e285c914b92eee2df8bbaaaa3055caa855a1a6a2030aacfd4b10f25559e2bb857d2acd56762bb857914aa16fc5294ca79bee1bbc72b4ca3994632842e48ca6994716fc2e28ca2ab3737c46f683fd19a956662c08d88ab2f051409a5595809e012c6a0559381ce49f2ac8c6a10d5a139aac7c3dd0bc556362bb857914ca16fc52f558b819a1102ac4c5790afa0862ac3ce4d0aa6395aac2c5fd0a31560e2bb857d048207eaac0c53d08fa1452abfc40f2afb0f4c1cd556180825582abdcdb71a560b1c6fe557987a603e42098478aaef22449238320aaeb33940cc8d24aa971d54aa55573a78a0a3aab8c3cd088955be3d48746aadb060c0bf92dcaad7182cab4c61300a2015c2225567847e07eaab2c14b044e52baab1cd811af60b1c68542a7823e0a9c16655618216026496e555f8d861c7aaaec63f0da24b3aaadc5430a7e3072aaccc1b0a82308a985c3d126151d5e3ab84f8aaaf1d4c3e7928aaaab18043048282aaa7077c15d54c782ba531aaa8c109025d553e246813ea61708ec985554d87e2110226fc4df09c21acaaa5c7970391552611c8218aa8f04240ab813eaa8b075c0fb516984e645a2a46c47d2919550e15b825d065d55060af812eaa7f16e49ef85b0a29716641208592a07b456c8a582f9207954f60b1928ca9cb1ae4a72553b8cfa0dca92bd2570aad54e60298051037154de0c2881d2a6d5436244950caa6f0614a9a8336903b1ac440e55358c36097412f8874aa671b7496755318b76517aa97c23f03fd51463749450a7a316fc9e8552d8af21ba4a30552b8976107425c5461890e51829dbc6db08fa4fba990d3b7264154a69f38722a56b4ad428c55278caa4bd2a92c6d509e2548e95d9521a79e1bc2a8fc39d088e10eaa8ec80910fd546e443884d0cbd207629483f7103954661d886e909c5423e36d908ea6c31d549b055178b921bc2a8ac1850661544e2989234aa23123ca8652918af24a42a87d2c111324b3a925c6c9249554360c2947aa9c353842c2550b8ec202baa84c0e3051e02bca83c75f0f6d5416a7086f0aa0714e491a5501a59e17dc18f54ff907a2172a7ec24103fd53ee1518758a9f30f5c1cd54f787060ffaa7ac82311121c3aa79c63f0c4a112c32f54f18b7653be1448660a9db18fc36885c925aa4b3aa75c38d07014f4644a88930ed220f42c286f303ca4f42a74c6a505c5539e311870ea9b3536444a4837906e216aa47d48f112553962e48582a9c7188ca1b54e1906e21c2a6fd237259d53763cb81c0a9b716f42c154d9909a1982a6bc6bf067a1c2a92bd2570e45535631186bf2575534e1cc84bca8a31c14a2852d5a5aa197aa68d381040e21243e38300a99f11e40798444822b04fc089c11502261aca3b9c39f10021dcaa66c2570426532e329827ea99352c43a3442b8c02183c21244238856181c211441f883e103430e54c581d21e6c22a54c3856e097419a54c186221f3c3be5123876e0ddc09191230711082e2ce820aa97b201422a54bb82b608e418b54b18f0204caa57c0e1006e012c08187510eee529aa55c6090c36109aa53c1990245528e082818d02451e2e1ee85e30b32179431685e2888720043c5443d887a110a83cc04f009641e2a50c64f0e5d1d9e1c487eb0ecd527e2f2949d810e1422a4dc0fd08f152560408508a72f04cc00a8208a70b0fac9cb52d98caa4e1294cc6950d4612e2891c7eb0efd44860b385089b0f1e04434468f8c464b6225fc3bd0ea9129e189837289371b1c38f440b8816106430e44718936129c359401f803e43d423880fd097d11c600f90f5292a449c23883b50d1e44841e183b7077e44b48919125048a) (ReplayFast.packedGroup 6 0x53c610994f0ae4b18d4212438b8b020e2ab91c1931d9d5c8632c8440add71184b75571f80aa015c2dc55358c7a54d2b8ec3e108055c6e31e85c50da61682202c5fd04a2101401b922eae33171436986f2959b2b14a2f8acc8dbf15c436f571787e24c12b8ac0cb01fd0e3e018838f2d955c4e28c85fd06454c7632c931cae2302640c54ff5a22a06647fa570f8cb210eab86c0e926cd5c2ea728837906e197ab84d2ff0a315c1e28c86e58bf2219a36fc6df10cd193e09884ec80331e9400c45b38c9e1b942d9525587ce4952b82c2570426078ab81c3e7084d5c06303867ea50f18c4943545b8dae516a41fc6e9107d5bfeb4f81b4adfb3f5c85181931dc55bee7fd8f030332446ab7cc19f22355b4610396d0aa6b1714330525588c2110240ed535103a0cd2365c6cb24a95bde65a85bf19755bd619b86110c361cbc3518528ade73f7c85281931dd15bc6855910d031e3bd2b77c19b033a3a62b76c3e10a315bae1f39304add303dc05e56e78c02183c21052558c6a164c92a8594a9ef53dc2c956e580ae0ebc01956e38c1e14a2b70c0f9274120264048858adbf196413f4cb38b8a32cab6ec05300a206dab6dc3d12da95b66b3295450b561652b6bc5e50b295b568a585e50b255b4eb65808b07ae07dc2ca56d18da618f42e285a127aa1bcab67c423084e01141f652438b2a490c2cc56cd81aa06d292ac1f324a95b2e2cc914b03ed4c1632c9304ad93096419b56c787ce18c49c396c5ad3e109a2ffc3e10bfe214c960882110f54f76847847d0a864f7444856c3813202eaa74c69529d153c6329827f29e216cab60c259254d5afe066843cad7b17dc96752e58c4e1af42c245238d620ad49728528892f148c292849707ee00cab5dc49507ea1482b5cc5c92d6f523caae54d98c7e1884aae85c929b15ad62df9380ad671b042e4969a8a5b123c29656b18df2191c127835510a61f5c41083270d221462b57c5c92d5b0d5cb4d93e7a8ee557223bd3e7259d11d623a8476a8b3535c9919458ad370c1c36b86f2ad030914b4056078296581aa37c57928dd4e76382939ca7831b249e056798c465a6aafac22b2be958461db9610abdb013caf6437f80ae0dfaa87c6dd2a1d57ce1e49678a6cf041c9b3555b828a57caaacd55b2ab152be0a294ae8f17091c3c5549f87ba527aa68c6e129a11a1e2f88686aa6718fca995673829a59ca0acc05302b157ee0a695faad57037c22c56a981c602cab53c0df26e558061e19600abb70884aed55a582a65692a53c14b294d52b606c94ac8417089c10553cb8da64f2ab43c15d2d0d1b1e1a586c68ad3059c2b4401d82560072036c24100d95a961239634ac0b0f5cb02534384424d0aa72c62129c95a8e06c94a4ad4308f40fc4acf8c462b3aa29c62328a521b636c886c90d3050c43448638db2218a42ac6fd10a921060208840ab43037414895a10f695a7e04b80eca9431b94a5055038c6e540a956c1d725594a7e021929ead3b196406a8286aa1f0d4ca87888cad374fb4a995663856a598a7f2c1991fc95a66960888b0e195a5e2ec8394ad2b05cc28b56938a2e5a46930872aad1f17a42f79498ad1b302c61e835116e94cce1219332ad1708f40fb56898d2a08e42d5878aad0f137409f5685878a03ac3a356838d92165ab40d3310bc959fe0458089042a00b409f544583ee51140fc54b3844e1604a59567d84b609ec051567b8c0e1102b3cc2332cef05543aa47f3807a1fcc3aa800d071159d607b93a08ecb184430d8444802300443b25673858e049ab38c0f9082e162ab37c025073559b605380a50c3959ae3649650acd303f4122867b053d599e07d8478ac7f03e4b1f5665a5d20862b31c2b30065598601881f8870b075c1c2565f8c960f9c318861cacbb21d40c3c18700654d1631583e107fd05660ac9344a67f0aa4180933f063d501e3829406a5af4b5c33153dba7b60a8ca0f5495896e12d4366928c850b0214a4a427d850a184413e555f8c66557a363d2a70d8e182438f565b86d20b922c3c8870ed2161aa6dc62129b5596614c932eacaf0dc433f40f581ea4e82b2ac24f10e5594e93c8422ab8b040cae2406b828601aab28c62d0b29593e34a84ba870f04641c3564b8122592ab26c5dd249718d4925564b81b202c2b24c02724f1591e0e98208ac8b00f41df9310ac870f3c0465641809e4d82b1fc4130171361e27c8d87101d571e07c95c6ac7b1db49b9563b824252c43ba548b81020c5a00ec02700460074016948aa3334664179919e8ff71e1c3fd839eac7304dcb1bc443074558d60b48316ac670f441d95631883a02e2acfd59f038158be07a80b8ac5b03d493c55d382421ddcae9562b81ca0ff40585629812602c2b13c6e7287d58961dc839ea6cf05149b38134ac47091c04655ef8f9e1e22ae2c1432bde5712b10c09101b24dcab0fc79503955876088813eac370efc1fe8199298958661209280ac2f1224291456987b215a428444bf809e12fab0ac01d00460232b09c1db0575006e00d802101190df61be839aac23013c1bb93d8a5070f6c2b09282ac1f091c2f154a38296528ab06c1190912062ab05c2db2511582604d809d0c39581e01c81cb0f2a1e5c3bb87550012048ab02c58f0735580e13980c2aa8b08d4aa255d580725752b00c3770b3a0e8220ac4150ce20182076c0ed24f1)))) (q (q (ReplayFast.packedGroup 6 0x198e2c9879d018e0d4cb49955d112a2134401863f0d8a1314a81863313a218941f0844b29ee197a201ca2f1186230431283e10896197c33184030aaa15642e885cf01c613dc989479d8e76031c4eb41ed8d765a6a063c59306a65a4caae8891248e4b9c449883d112a1da431f86d705521bf40b987d3187621cc190824b0bde17ec12a82530676031c35c96b90b9253b4a8b886506160c242c283c508fa217c27c88190f4d031e0b9832106761cecac28861090a120c47888f514fa2b5c3a2874101aa1db43ce81c72d3a031c0f692751eb9164e1a996932aba225c3a58895109a18fc262873b2a061a1c2c98a4714561894225865f0b761714525945f14721504bd8459386a65a4caae88950ed21314a8186872f7e164cbe094ed29ca112c01e897706f1164ebdf83532d2655744489247112a213440186c5098a540c3438633158e18fc1a982a90c4a112c32f85bb0b260e0c20383ff0bfa543c0cb8326af835efc1a996932aba225c3a58895109a18fc26295030d0e3124312844b0cbe16ec2e28c8d2f86155427897c0af871504be0d45f18c95efe39d868715c55a4e39c89dd2d261cec39c83530dae0aa43e98af2ad271a1c39c8ae8a9b30c2c184931286f30d4caae88950ed2224c36b82a90dfa15bc35c94d92d7253b4a72886701d60c2c184845106f24f623e9c1730a7e1f4cb4957bda8be28e291fc4f1247d5eee894819d1e19545e35c9516af7305b4a3d57b787aa12f200cc01903d15a4e19385f70bfa5a4abdac85515095eb6096808c911b0e0c25e483595320cec4ee44c586725eb4baf84c52f6a2bac29f888d10695ed619c82a90dae5eb4baf9499098a152c1a982a9150a1224a3d816d06424b0444c97b3906a4bb42a08b03038e2b7abd8c4f10aa95eb626283392ebe2bd493683392ebe1b5c1549499098a2bacbd6816d02e627acbd7c1d12d995eb626283392ebe49b457586d705520d4c19092c10a362264aae92ed2f5a121c27d951916055eb639e8c7c911b2244923888c8a374b0444c87d9104611f42a1872b0bea146a446c339111a277abafc6d70d6e11daba1c53f257d55de06a82808e3b121ca8c44c586720d3426286bb2aee1a1e24497ac898b0d3419c835305521b5cba1883d0f7e1a1c23d97af0d8a55dc183969b059a0b2c26286f50b7604740f284ef09721c74baf87392f62224492394192f665acc4ec817315c95ece574817313b95ec61a9955d106a14fc574557786a60aa439c8a9113962a640b995772ab95ebe19c86d706a60aa4343847b2f5b14c492857ab889653b2262c3390dae0d4c15486872e8620f43e187bf060e5a6c16686f505fa040c0a183c9098a4da2bd4c1732dd95c1e0b99706af4f0ec4276568f8c9618c423183670cfd22361a9941902e62baa23bc2a906a65a3c385888d08ed2c6e19d8b1aa917020ca4557a58dd20ea427156bdad7a0c9abd1c6490b69175e2eb86e90c920ea42d8565595360cec4ef4c3b8c8e59523accb3d2f0630ea155c57505561d62bd0c6e909cd5e4e24787030dd25124bc984e2a5f318f497c4477ad1e11da446c87f0bee499c4464711849e1c42bc0c19d13ad51262bc9448aed316ec2e29768aeab22443a49400a9bf05b432894c30dd25d52388c711063d17aebc085eb0be2537c95d570b8b925c2abcfd6e50b715e7618981f8af37020414f541f8ade507ca00579987560e02bcbc3572e915e5618396d0af270acc29183af24d151262479448af23081c3ea87c305f55e3e2e286d7108a20f4b8d82f10de5071e06a978e8197020c06593c6838b071403181c6af1f1964a2f83b124d61d9421e83e705060f6c14c949aa9e3095ca7847db8fb60c9aa2ad2470e92515418f578d8b8a21549a69380af1709f411d93c6af13056c09f56798c7e59e2ac2c1732b0a0c9aa82c5c92a0a5392bc3c5f7064d5e1611d821aaf07081cb8d57818dee21944338891110a521abbfc5c50b3d5df636892c2a4c32184930908eaef718fc8475779acda062abbbc6fb0e46510e4499443112114ce2999252aeeb0d54aae577386762a4aa4cc3550c8e093ca4c42c18b0a0b04379577190ce207c289576f81aa1964982861b05055db614c827caed718b42c95487a90e4aea436c5bf10d95da6a2f8a54aecf190c2d1576585320dcabb1c24f064932862e48ca0aaaf08bcaab52f98b8a5c6497c866090d70cf443556d78c42214ab69c1f72da65b5aa29d45325755d8634c8577253e0b8abafc6c30b295d7637386b2aeb70b54359575980860104174575787621ba4328953eaeab0ec4a9f5753866e1a94397575181aa09f2a21c86725ce510aba7c64b08c619fa343c6f90d0d5d369a880c4ae9703549c357498c8e4b3aba3c63f0c4611daa6fd4df10fd5d1606a81b6ae871f54ba146878d0e1a4c43392c12e87224ca8046878bf61a1ab4cc0bf04e94f562df93cb27aa21b2435d69910d54c1e3269306ae8318c4022803f2e755bd60c296f4ad8f118cb63573f8baa19fa97ac6e725e95cf631884632e055cee231973987ce1092b9bc62b189d58ee08181432c753aae0cf8eaaae6b5b94a9f54fb8dae53eab99c6330b315cc602280430b3153de2dd94f6a22b3b1488b83fd2229515e2b89456ae5f16ec33f572d8c261acab95c4610ad9148e1598522ae53598c359572788924d8290bc65d242d) (ReplayFast.packedGroup 6 0x540636e9500affb1b341c2821504720b8abfdc24103f15fe6a61833106661a7435282b90c12184412f96cb2a7e0dec01957f7856e097419b57f586ce4b1abf9c39109795fc61a49502afdf0fd41c0576188fa150cbb057ed813200ca902d2050e155d660d9809f036d562e232958aa8a31b34158975928a14816991832489a3154490242ef89a2134c1d082ef088604cabf5c39d291901763bc874500ba04827aec3e71eb9079e114828f0f721e843aa800b03cd5b8eb71872ea4e31b5493857e98c9254fabf3c0eb29794db60ec82608b07189c9b68582afcb0d1c19a57e38c361082bf0c73d14d94f3e9e7870e9feb19441d883eb035a111277ecff51df94f9e36893e6afa75f4c55e57df89de545abeec39d279716fc43152b9a5724c12436c887110a211c41e886d05e24f2a9f3d3e72a2d52c6a5887c925155f6e91b92f2afb3192c21d57d798525f560638bf2afa7031c60353f5a5fe4fd2be8c3e127b92f6e0638bdaaf9f0eac21d57cd8d361a5427157cb818e2852be4c6d12efa51dca8b57c7a8be2af2be2c2890505193e180839d0c9d1ca631f8728af870414be0c14b2ba55efe1d6953e88ef1b7423b5515868e5452bdcd45f0cee4feabdac6232f2e171497782690d1d5ece1d584ecaf5b0d1c19857a78da6188c2e29522af2f188cb8d951daa3a4aeab48c5432d222182a47c6d1291e5df2931d77d0896498aa31c65508754d661e783b2a57f18ac344868126b24afa393d2d328c61c9c41186892e85588e1ed9622af230fc43e957878da215049615767891214ac29057618db64fbaa01c47d28055d7e3648594ae7f0f34a4d80cb08f1164e12b8592a4af1b4429f9256ae77059c04683cf07b210f2b98c3a708795be6014802d03155af606a83f124d20eac93556b9a8ee423aadfc2212b7d4e5e3c287ad272d5ad635983870a3a062a999c3d5008a01440789332ad3714acb0b856d2d27057c946565587ce118c210561b81765b0c12f8334abf3009c040812e8eb71bec9d2847d0eb54ca63359608a60f18c4b6486af26524c1a98dc259263556161769456a5cb4b949b6d36d2801543e2449250aa0f4aac09354f782065752a76c3e110a553663579760a60f1c14983438b87860e2aa64c1992df10e3e31a838ea76f14fc9db53698c5a4da2a24c703289152a636c9766a90f18c4b9d5281a5020234028843ca9070134a64544d8aa2586a9edc6bf27b5512e01d95f8a7d7020c2f353d18baa4dba65bc5bf196d4e0e19d8a9ca6f34e0c8a35287898a4d34bc1523385525e4426245fb903e209443392c10bf60c927aec463087524260ee821c91eb18dc24d485f8c665cc23e9c0d524d5126e1a6849a8f1f18f432f466386a22c722efd4012a3a5ad22e5c3830b764eba262c2a926f112062b794832a2d113608194a887d71ba4bd343798bbe181c91a41a186f60e6a063c1a107d6198c06383530dae0aa457587d313bd06fe325843e83430fac06386d7034206fcbcb8a84837f0fac06381a11122491ca2597b483430fac331854b018e0d4cbd983eb018e513448485ef049606841fc8f5d0d720aa436b835311261f0c4598891248e1c0c33184c524660de40b68b0706421934b2a92870d9a15e435793d11605068637e82a911263d742b786d70d72219c23d83530f8622cc44b874b11221e3c41e88950ed20fac33180c711ea2c1ca2685ef04aa094c48489df15a24fac54d86cd089a1bcc37885850b060c2c18484ef09ea13c442f838309762b7c3cf811d249e1d440b681bf015a0682226c9090d721b5c2dd85bf0b9a172c581945f15be1504278848108fe155437a8743089a0c2c3a8544d8dfa0aa44498f5d0ade1b5c35c886708f6224492383532f720c9a9f5c6b90dae0c1cb4d82fb0dea4f2c2dd820109e22c0c41f8ade9ebb4fac7ae82a906a62244923832728971224bdc531d8c7e197a7aec70307d6031c1258afd0aee18b498e4a2f8c4a2b424c1d507051d23d61f58663018e0d4cbd5898306f117ae2a5873e8b271c0c98e43eb86a61b5c15486b72ebe0cfc2c989d507d617ac4e843eb8d6e1b5c1f5852f11e9164ebaf833f114a229c45088a3067a272c35b8663098a0d4c36b82a90b2614fc3ce89d127de20c4b3c8a2f0c4e11ec36689dd1eba2764b4b84ef24960e649b781f50976175409682dd2d0202340e78372a6d31924b9f4f5d8dae1bc49b486f491eb0d4c1548f5c8bd718ac1f885eb08f64aec43f8529246e499c47a53eb8cc6152c06392fca6d31bbc2ab855501d20f1ca6c4f5d8bd611ec2904a2f90e221bc3a49237290d25de364936f073216ec9f584b491eb4b3c0b6978691e3192ca26479d8a7e512a331c0c70e42198c32d879d0e7d23060a4936891670134025830090e71b3425a84b907265eb23cec3530cc61e744398663018e277c1a980c7098a0aa4aae8891248e05cc19385fd0bde4b9c449883d112a213431f851924c211ec3418adf09f6546458181d125f121ce1a986630f3a031c9368aea8f3b1adcb3c46638f3a198cbaf8865867e27723cec6630e7a5d7c19f89d68cc7198c0638b068e3b13ec38e4663818e1cf457a45938c56512c9b885eb0a1a21fc91b92672d79100e39e8a6a818f13141a995032d2618fcaae8895112e1da4401884d0e96164c063879d0a7e198c20194ed29ca112c01e88b306f1)) (q (ReplayFast.packedGroup 6 0x177c30a86af1b7636841798d3300a62b0c19b9551307e343c1638948911f0d9c6de45c1967a101c2e08ab10bbe15dc2bc8b8f157a30e42df982a8b83182c30a857924ea524c13f44078af215f4a6c821d0bbe32cc5588b3d0c2a15dc9fb89b31b8e0bcc1788d33303636e42038b7312562db44978b790b8253642bc857d043a185459e93f71562371c17882f31a6626ccc0d84072aed170611786af0d320b7c1b48d0f111e35f40a685c10b7a4ef2203cdb9198632cc5588b3d0bbe1a8435686af0aee1a641a8826704de09b46208c3919e206b40d58d572e5a37441b98c2b0672101a6e3d4d90aee15e430a8b3d27ee2ac42be821d0bbe36ec4968b6d16e6371c2df98609b8f15f44d985772ff526ce2bc94d90afa08742ef89b31b762cf4558861527ee24b454349b38bbe2cf455898250b76617c01d86990d5e0b8c17385790afa536410e82f1045626cc6e584a51b9926ce2bc85770bba2ac459e82f102aa57641b4873d0cee36e46be8dc70aa60f144d98e7eb04b15e42be94d9043a177c59e8ab1304a6182a6cc5df0c16185435785790afa1a6413194d9272a09fc141821924ea616410f82e305ce616cb4f8369304a379c6bc8ceb1b3e024c0c79508a9b3177c1b394d8b05737f4abd82f330a1536630586150d5e1a64a6c82e3303609fa659cab1167a177c2bb857930561ce41a685dd19665364c30cdfd05e2374ac2fcda51b6e0bc4c2c8da0b05715f42bb81fd0bbe15e439c85dd196660ac38d8e66b0bb15dc2bc873d0bb936fe2bc85770bb92cf65588dbf06ce2cf299bc5790afa08dc10c496592ca01543058615266e259292ec0952b4125963578964967b2cf4305861524b9616e020857d0af6027c0858032967b2cf454358598af215f4c29c23b043136fe6df8dfeb0871e4c0e04dbfb0862cf43578dbf30a5615ec2b834106763102c2bca6f067a289ac2ac6af30a74d949e18a86a6cb4d945855843967a55de2bc86990bbe1abc17192753036143c5434d419a6635442ce8d408a1f182c30a9576880f143c2034e298c2a1abc1b3832e9b7f15e42bb8739196617747144b3d967a15e42be8263043a081c6df40c1812a03043c94b3d8af22c122efd8453086177c59e835130a636fa2efc5df0d5e0d8c30a832f0aee15e461c85bf1579614e2bc8b3d3086081c58258438bbe15dc2bc8c050b7e3022496c35112592cf62ef860b06da1854c22827f0aee15e45b985bf16d924b655e82071679177e35783630c2a0cbc305836d308a09fc1b785df0af2374c70c8de71b3e38a44988269167a2cbc496831b05f235e46a8811125ba0264c2189ecb0a355446a8584bb09a38ea65bd84b1b1532ce65985770af232dc65e5481a9020f241e38e48a903520472f584f877a0eec72f557f8aee15ecabf584d9caa16746e3584b9afa16746cf45878c4e1af42c39400b0930f0c1e48e30b08f36acaf88dc2b08b15e42be9548938338ac2c08dac92cb60fcb64493192ca27041038930b08706746755841ab32367ac1fc17d03024b72331c663171d60f66078b83067a2f422efc5790afa091c10c860b0c2a15dc2ee836d04fe1ce42bb857916162bfc5828a870bbe2ac2c1dcb0b13c260e619f8ac2b06f03dc00d9278a6fb0f74c1a4d07a6fa06640c78d06b06b0914c0058258aee15e4c128afeb06715dc2bc82473065382ea95839a99b3336470283fd1c1560ce1eb85e2a79f4f3c379537da6fa342ac18c3dd300160be0428083300160b6115822f1b4560ae34c86af05c637f46db8e1905862a72209c413073560a62bc857b09b60ecac13cda10b02370ac12c5bf1609608e29a839aab3356646bd582181a21102ad3d5a71ccd607e11d8216b03b112c57b4c938a7a324a659c5c90aee15e4659581b8aee15f4b5055e39b3e578c6bf55e79b661604719400f801e529a9ebc1112bcd168636986b90b7e4f5c2d054bf8aee15e4a5f515d858a0b1c8ae581987b66002c0bc0e1029606640e0533587b24cd2c0ac437036d59ee300967aa5f7121c97d5813839e5c52c08c62b0d6e1714a8d9370af4f1adcbd3580f8caa0f9c22257cd80ee01cc28453198c96015c02883e726315d9e1e783d908755b8e98297290fa55a6e32583f10875125eb5d9269092d58661a097feaa2b010cb0c41eb824a00540f554a985625452637cc6f0a82150c6434c6f98de14fc634417baece184c30d860709f614ac247817a885b014c02b84ec82f710b425c84b70d9205ea4e1c461084514b6b7189c3157e0614a9c95370a5a493c4c8452d830a54e4a9b854124da26b2216c4fb0e065544b4d842d09c905ee27d817b0a5a123c1be808907964a34be684b88c9f1b6410392f306ae225444988470f86193ca5456f58a9a4492b71cabf138f0614b7a86a50d625b8a4e1cc3f138e270ca9b442d886210b430e580d85a654b2b21c0572c85602e1f3838d2f315eb615897acb01347ac786819f20113fd624783f11fe91c9632387248a371b6c28d580783323beac02c3e72e415ca61e683b287ef1b34381861307ee5ca2b96c7032e5a14a2919c6e12465600e2bc86e9076219441f586b30b72044caa956d787e60344222484f8ade5b5a203c56f0c4e213c9bf4401880e17b420058018af215dc2f15497afb621fa392c72530021a14a4b5801a59e1a04392553386a654cabffc6230e15) (q (ReplayFast.packedGroup 6 0x1d8e7168e35026e346c1e284f91b7208840848d3e844338d409b8d1b0082182c3098db91a7e014cc1092dc82cb03a409b8d1b0aee12947188153078a07243cb87cd10261d8c15e81651bda559cada8dab2b861d5427c8221045a131c6e18e39261638aa3b1c1371a36554469f8db909f105960a985790afa059410f82250432370a0b2c3110dde38e4c2c89491b8504de0b28ded029a1d8c09b87ab1bae223c66e803f1256330c6c495a901ce026471996711c5a38d42a88e1b039255ac3cb92dd0f9a044418882f31a7d330e4478cdd007e1eac08e860b0d5a185435785790afa15ec6618055167a08741418097035651e2661c7ab1bae05946f68e1b1256047435786991b86143c13482f12cb62c32447c763026e06646c4819f111d2cf630586150af215f40d48283043924c62b28d888f571d8c09b87ab19ba066466147ab86e21d8c09b96752b511d8e0b28ded045e08ac6eb981b1b5504de3b181651bda05343d58d3f020624ac0909577026d24ae0b28ded0aee15f415e8dc6826f040c0258e2d02ca37b40a680390af215ec3ba877b0f024c441da95c1077238ac1d984c1026e0bd4c2c8dc28f571d8c71681651bda053401c87ab167a1dec498892b19f201243a8879f24f636ac16395dd02414d062be857b007e5fb293dc7631c5a24ac67c860b0c2a15dc301857d3036375cbfd929f1c7219fc6e182810cba09ac4f4492b967a1dec02981651bda05342bb857d24f636ac02193d71ace04144958120a4f72cf43bd87631c5a24c43d581651bda053401c82c70242002400a9340967b1d8cabb8b3c842f08dc13b8216967b00e43b18e2d0f5605946f6814d262201346e181651bda15dc59e82eb1b560b1c4554b3d823a1abc2bc869924ea0b9a3d5c3b5078a0ee459e8e308ec71eac6b3810502ca37b40a68763057a04843be87cf023a1abc34c82e70af249d46e18bb91c351d8e3d58d67020a05946f6814d24f604843bb87950ec636249dd95d11bad4eee0b2981b0f56359c0828ded029a49ec090877b0f4615e44df93371c72611c33e8bbb8b922eea3b1c3710f56359c08281651bda053493d81210ef61d8c6eb93bb277a33729ddcf51082e38ca93dc1651bda15dc2be8dc7858e07f46d547ab82ca37b46e38d890f560b14447c3691c091eae6e38d892776337493d81651bda0534aed8cf91c36223c3d555db9b8e06a46c4527b81c60dc46eb4dc7a4f6039c0708dc71bad49ee0b28ded029a07040b28ded1bd236aca6c82bd24f553662bb857d03f949ee0b28ded0f2a1ddc0a681269bd31e543bb967282cb15e46f498171bae0dbc6c4814b02ca57443cb94d924f638e2ae8c0e703815366c0b8dd704620dbc6c480e70296559c01c87850eaa30e4a6c416582ca37a40cc8cdd277759c47194dc7acea33720b2d3bb1b12371c3af8d6702ca33740c993bd06d6375a9dec0e32ba105966b381652779559e026982482cb0594c0c81051b8e1ddc0ca8121057a0b24ab38daa82cb05946f480f9007e371c3cf814f028638c469f83d9251e05646e1823f1b560d84aed8e04b04b61146e153bd9b124eee6b38dc70eee528a6f4c0391c5a4ef4c228dc32aee605c6eb836f1b12052c70d8223009a09a46f493bab0330d847025817b08a370c6e3879f302e36acaed835f1c09605e12196038aee15f40fc55779c5a24c607580df01ca24c29dec3b52779371ec228dc31b8e34fc3c195771b7238d2abbc103028604dc17c8e1aa9b334fc2bc857b076a4ef4a498e39077a38ac1d984c110d1524e1239818850f0ed435086af0d4e15e434c8e310776564414353bd8aee15e49de4dc79b8e386a9ded60f2b81371e6e18dc704d20db46eb4dc79b861edc1b68dd70446371c71680eb052237a62bb85790cb619742ee8e389b8f370c1b68dd70446013401c857924f638e461c8de90ea2039c6e34de98296371e1b78d889b7313042bc857b0992133c71893591c5534e602682270ea11eae67c8069294a1eac0904cc386e23622659c0c5272e1db261cc3b530920ef459ed8291c5526fe2bb85792bb126ce1da98352b8125261788e1a926333e466e8dd7125b025c9d1492b857a07f2143c37f1c5501a6305861500d20a1c99b828280d333e470d888f01220364495876d0f5a00542bc857d043a370c0348d3f020e040c17c8d671a36082411282211bda21046d5406999f2386c447809101b224ac9a887930eda1eb408080ab00a601a46b39399020a010468d406980a6386c350860b034e38d43978d89080e01a402098171a3501a62bc857d043a370c00a956d00d20bc44e48ded033a0d8c702406984122c8c034853f0391223e2bc857d04c609cc447492b8af215f4061960304c6223e10e8dc28bbf036c0738cf28b83063498944078af215f4495892d0bbe101c447821930b201f44b285c0880f24ac131840719660ce4c2a45df925a24ac5588b3d0bbe182c30a86af04020be41788287158634dc0d68336925b24ac2038cb315622cf42ef860b0c2a0c649b2892d04020bc413f83671bd124b62038cb30632177c59e8ab126ca223c99b860b12561854141834f06e637a40d582f31a71223e495860b0c2a223c13f492b95622cf4496892b125f0d44543492d950e15e44988ab1167a1854357892d040e0cdc4df983e925715e42be821d080e15dc0fe8ab1167a) (ReplayFast.packedGroup 6 0x30e420995870f3606447098e331b6600ecc00821f2a951e6e1dd804f05ca054c03483d708261e6cc00821f048238e46d7479b87760b940a985770af601a41eb839b07f236fc32d879b08b938e601d93609c57039c0708cd29c37351c3a8875f016233926e3d84f1c7e0f247234d4782a605146a34d89809e01346e24cfd82a6330e0a88df4976f00ec01b8cce81830b9406081c2926303a467e477d9af239546a8970d0edf397caf58e4685cb01a43be8cc30ede2edc0778051008a1abc2bc857d0af61a6449883691b1212a41ea8371011a0dbc71582e500665364067821d049136261b78d07994e399a67bcd6f1af21bbc6ad4bbb9412031c50d4bb78efa1dbc661806917760da45db4bbbaafe36225dbc36f095e1abc34c82e529b2345c5db8d2b1c325a7c675819f13952ede2bc8bbb176d1dbe661877d0ede01a468084a119fe34141b78cf58dde33d2661c76f00d2330c6838cf69183041c4604d07895e340267bc0690ede330c68383d7306a33ccc198cf50aee15ec2dd860b0d5a185434c84b92b9a33dc141981f19e209a41788b2d0b062c9a683c4a11a01330e03483d70aee15ec1cd877d008a184c30181591986341c2508e2d084d341e034877d02b2182c3098e1b0875330e1eb85770af60e6c3098603095e5b120acc5770af205623bec76f00d233b468383d7306a60cc66180690ede33b46e38d0707ae60046c08d7f045e36340758d0b029a00e42bd857707ae0e6c02880450c26180c2be823b048235f46bd9563009a38e46c984a1084e025c0198101024a1dec3be93112bea4a5c17a98291a6138e60268d7f01d6342c01c83c52b7d341e6618d071b8f12bc6cb4d079b3e36341e38d0b1b8e33340728d071c7205340a78d812666364a71cce391af6085c6be804d1b3e08b401d80450ea21ddc959929b1aa54ace10b8d7d00a215f42bd809f27ae00cc69881012906361617c8d849a0f36346e38ccd01ca342c6cf83c71c7235ec116803b00a2011430586031afe578c33f89051a0e4f5c698814324f9341e6668d0713b949ee35686af2cea046a6e3cdc728d938e66cb8d9f1c72360425086ef1b2538e62bb857d292138d620e946c9c670b7cac14e318aee15ec1eb98229c5b15f42bd8051012e00cc715c6ad0d5e06ac0d4811a9c371a84356857924ca06ac2734e0b8c425c2a702c9ef018e27c26f6c353080d11360a1844c9baf0244ad04dc7883a365a6b3c3d31ace0e6a6e1c14329ed19ee2bb85790cf536e61dd96769acf0fe4a56467b8cf64aca68dc6ad0aee15ec34c839b07aa12e23b7c76f00d2346c6b34dab8c16184c2204d898c16180cb2b4931808a1ab42bb857b0112021c039808102ce24c41cd4d67817e184c30584450c2a184c05480450d421ab435786a70af215f434c805724ca4e6409e91e709524e7a68dc0bf00d2182c3098413088124c643986ad0d320e4c25c815f2c2a04ba209c5770af60f4c209476f817e01a430586131262346c3b780992c7e110269fce631c82133c6a4476f817e01a430586130af234fc0d3844524ca13046928ce51a9221a404880d90f0e1dbc9b94d3f817e01a430586132afe11022c1c6bd0b05346e05f80690c16184c661844099f315dc2bd8099083a5054b184cdd80a604449a04cc3aafe365a61cc6ad0aee15ec34c83d71c1524c603484af095202fc350860b0c261ab42bc8d97088a069c273926482cb0f3cc1440699c6601a4498806902ca1584716416580d2152c0b28e34931b1a84356805300ae13a24a4c0512879223e33e949a905709b4ad0471f82c60f6428445458aee15e4651428782124b72110d46d087d056633b85dc826f1a641b4871e80d338cc71a81371a3601a40ac822102161294b3887ab1c62337467c854f006e012406c8d8906de55041b88ded034e0af470d8dd702aa34fc14382f32aad0886034822119ba10b607c84170179088609b8d1b094a02ac6b3815900d238d409b8d1b0d421ab4718854f0a8a362466184e706d238140cb89d282b338d403482211c62151409b8d1b0d421ab4357869902b2142cb96967119ba1eac2168cf88f570144c2d45458982131c3b18e2a885b38d4b10882b0a8905661108e3100d238d409b8d1b00821a8435685770afa1eac26084e7085a138c0ab810908660e9c96e8cf90092223c29c8f5119ba00dc06c894902b207e400d8d891b5603f4a5f81531bae38e41148c390ead2526041873908f1223e11086ad0d4238d403487ab09c610cc67c8049085a04dc68d804109ce042496e808f074e55440ab8e310a76105c232938719ba023401b80d92c7a15dc2bc85dd1c7257cc1898dec8f5738c43b18e2b098e2b5a3b1c5790af65ca2110c137094a346a034c0691c5a38d409b8d1b0a9a1eaa034c1371a36223c6c48e2d0d421ab43b18d670216129471883c50442252469f84e7118226349a0985b00d233724a4c1371a360104305861300a64f5c2204763826e346c7168e35008205b42528e3112921d8c40793510f0236e469f80530212330c96e8097011e5a9c67c4db9820e36e409a4cc38082014c08481ab2731252609b8d1b0292055469f8ded2aa20b6c702894919ba065c4eb4949826e346c495c1090082014c96e860b0c26025c220488f826e346c44781530f55223e71680e9026e346c0e4879710261d8c3d5c4a51c61))))) (q (q (q (ReplayFast.packedGroup 6 0x391c027803726c1170e723804f05ca01a4049957f1caa03a4ad98153290212bc69580390edd030603480932afe520417285770af633f42e180c10eba397c72a8ceb2b6603a4257841d1a560e6c01c83cb1c8e013c3b7c7570ea21dbc3bb8cdd294635e23aec0690126170c06082e519fa55fca4085770af612bc3ae8df51be23354689855301d2107401c839b079637bc02787570ea2132c3bb8d37294633746ad475d80d2024cabf84af113a170c06082e519fa52043be809300d212bcabf82e50dde3924074875c916b0414aea489d80721bbc691477d80d2024c2e180c100921bbc6718e3519fd1d7604982e500d21d443bb86ef1a46338ca518cf91add170e2bb857d043e170c119822d03f236922e1c21f0af215f46fe82250432374a060c1fb05ca038403480932afe520406085bd095e581c69545bd85ca01a40cc84af1a55030604982e500d203042de8199095e344a2dec069012655fc06081fb05ca038401b8cfd290216f4b208dee818301a404980c10dde12bc69140c183f60b9467e8069012655fca4081990b7a1bbc0608e3e8b7b15dc2bd83cb073614d4ace41fb85ca01a4049957f1cb5030611982e50332038401b85770afa013c3a88777024e59cc15e81fd1b61024e04986ad0d3212e417280c1031e067472b8d711c26582c6fb81fb0dde399a0fdc2e501261ab434c80690efa0f4c25c818f1ae21eac6808091033a384cb058df701c215dc2bd839b07f219ecc2c8e331bbe3734c16826b13065aa2060c0c119c9024e3be81590125033e1dd875681271df406085790afa024c04180fd043207ea049c2e50eba054c2bb857b00d21df41e9839b07f203042bc857d012638ac2e18219043e3394067959124ca371caca9088819f0b94060877d0aee15ec03483d307361d7434c85c319ca15e493a8bb70afa086410f821d012638ac0a983f90d5a12e40228287011e033c05885bd1139170e04980c103f73394ad782e5018238ac3ae81530aee15ec034877d07a60e6c1fc86ad0d3212e42bc88c32b2249946e38d892111024e3ae80c10aee15e499b81fb00a6015c4c688c9118a22d46a0876f0996170c0498cde83f74cdc034877d07a615dc2bd839b018201140fd8ce501274cdc172875d02a615dc2bd80690efa0f4c1cd83f90d5a1a6425c8579006e0384461959124ca371c6c487510ebe02c4b2580931a021eac6b848c385ca038401b815300d20114143808f01621d7c7338dcd079234e244ec89d26c507ee35685770afa087c9bb887303f516f62bb857b07a60e6c2bc80491186231c68285bd08c6232a44ec3c9113a341244fc231045208bc6db95b51bf922762bb857b1ace01a23aec5770af601a43be83d307360fe43568699097203041728ce301c233bc3ae9351113a19ec6ee889f19fe0384c2c8dcb04d6529244fc77d00d20f4c44e86ad0d3212e42bb857b07360fe40608ce305ca0384677875f0f2a0144079889f028233f4653c2472629227e95482e4913b1df40608ce3113a227ca3f8ca699df02c4b25809319fe1eac6b74ca78af2276a44fc77d0182338c44e8dc71cbe38fc02782e501c200dc2bb857b00d20f4c1cd83f90d5a1a6425c804500aa329c67f80f30f56085c6b78ddd012608c40588e1b0ec2554444f8872994f038401b85790afa592c3b08219113f087c11c8cfd097d22762bb857b00d20f4c1cd83f9086652b467f477d9cae0b9472680e900d215dc2bd86030182184c213839b07960ed468d958702a61df427c881510261e5c44e889f19ca390401b818f033a013c6b88e132622582c1198df6913f03a40e5489d80d215dc2bd86030c26109c1cd83d71ccd1df603485770af6180c0608613084e0e6c1e5877c8f37333cada8cd48efb39042638e6281830b9403484130182171e0748e4c818301a406084131c9a171c68d83f905ca575c3cd94812b0e53122e3c0c10f360b942e38e668b9b35c40c68d248b8f34940cd8e1306c6329a060c0690826182c30980c10f56558402b843e8253011c2bb81290b7e171c44e806e8253011c2bb8579136e227c2e6806e818304a403484130f360b94ac38d072b6a0304aa8812f1b6636fc17295a52902561c0348e6719de0d8c3be4cef8af235bc6aa8d2d007608b402587570982132c9328d688183341c17282db018235c43bec1911c2503063018d072b6a01a4209879b29020b94ac3860b0efa19fc71c80c102a6395a060c60b0c0601a4209867f2b6a0b94060929726ee33bca3683f9298a3932677ccef1b5e33c294bc2432b1138e612185790afa35e46b78d5502a608b46d782191aad36be01d8dae8efb1e6c3be95b89b5f01349b0477d80d2104c3cd82e52b0e56343be428780a60a1a3bec06908260b94022857d0af6397c3be815300a6042401980971b5d341e3cd8d069b7f36fcadc4db3882636ca6dfd58d0ef936ce013860b0c064e8c33f477d85ca01a42bc8d510efa4d9c2609264825301a43cd80450d5a15dc2bd86990112021c0398081073621cc25c812902c2341a6d7c0c11a0933d667a8cfe8f3715dc2bd806907ae0e6c1fc82e50826561c2bc8e5702a61e6c93284c11c9a30e61e28455267613e23cdce411cae01a41eb8c3905ca104cac3879b30020eec027815300ea087c12082452ac235646aa803b1cfd1e6e72b83bb009e0b940a9806907ae) (ReplayFast.packedGroup 6 0x16c0318067000a0e0c1bb82211a1e609c0c682450eea1fdc1cf84c72912159c6e54245842e15f42bb96a11b42014401f809725ba040409095fb059236ec1af8dbc844300141bb85790b3a580455e87f9044236a41aa835316510886002803d0aee15e40e985810e8605dc64641fb8d5e1a6435086ad2e5a01a410b805b000a00f430a85770af237446da8d751c8639a40e983770b021674b008c8d0ff21d0c19b81771869072e1ed867a8253025c028803f25ba0404ae3809281831fec09a40938262018c0338005086634fc720813506ee1fea034c0e701d2177c7158ddb012e571c6ef400580d20b94060800503f638aa002c2e50396052c0348005094212a409480932aea070200bc21f046208b400b409380d2104c04982e500d2001425082208253024c1728069000a12842548795025255d420982219c9a1544731412980d200140e582e50eee528c25084a91a360fe4007806b0252088466e8d48844301a400284a11ae104a6034800509423392049c129012601a400284a10952346c23184610a8904a61728069000a12a42508093082655d40608e2b0396052c09482212c3e0b94034800509521284aba80c11c56072c0a58d1b07f21ddc007812719aa0af41639583199d08861728069000a12a42508093082655d40608e2b0396052c68d83f919d6003cb0f41298126524c1d2400f8ebe1ddc007409384420e9409480c1048a024c11982311ba909161e384548127024c12281cb2c0e0b92049c221048a180c0348005094212a468d8613084e0b940e5814b007203041fc80931c9a33741e38ddf2b4e3524118845d00964ce2094c60b0c060304110867f048a01a400284a10952346c17281cb029600e41fc857908aa114c1d283c70a8a13ec93295a702524cf2229c0c10af215f410f82192b5d0e9603480050942399a110c5770af21774034800507aa15dc2bc865b0bc601d4110424581820b9407480e71bb508860348005094212a468d83f9044220142298e4c8443184c305843b0c0601a400284a10952346c309842707aa0114305857924ca60a42608441012e4b740808d490f0a565c17240c1844201a400284a10952346c1fc82e50396339407080c11c820e941228d70818301a400284a10442339430184a91a36184c21380c107f210cca568d00874b0b9403480050942088467280e107aa180c2548d1b0c26109c33d8e670396052c01c80c107f20ef41d28d012c961d843af84bf1a7208cc6e698451bed0e96034800509420f5430184a91a36184c11084270cf6399c67281cb05ca0114028821727ae3734ab28d48848b528ca3483a4844301a400284a109523494b3a8069000a128417282210b0634046b894a30eea4d44b55422185ca052cb3a80f700d2104c060800509420f5425480450d5a1abc0288097042e4b74080811b02ba60a40468d891c82087c12282212baa0ee41de8e5488ab01a422a80048b7b0ee4988458380d200142098455894239321d0c3bd2621088603481fb8826001425085c705c9072e03480050952128469240c180d2001425084a905ca55d4b3a809380d2001425084a90b9a0b92002c069000a60cc0348093000a0f5c17285770af60e6c20e84af2b9a011430a86af0d320304ad8980104820b9c1a7833700ea60fa060c0050b7603042c182e500d2024cabf8577000a38c472d8a5281830b9403480932afe15dc2bd800507ae57347188e5b14b1005e2bb857d03f2368a002c005043e03042bb857d03f261149bb400580d2024c25780051a460b94aeb80c1002e04a403480932afe392407494810efa35bc0e58cf919c5072e00282e500d2024cabf95d71a46392407480170072397c71f84bf0f2e07ec0e5401783f60b9403480932afe001472480e901820c0ca4085770af60f2c1cd84af0a6a0fe420e95d71a46115467183a10332201445e8754800b01a4049957f05ca1d7417280050aa6030403480932afe52042e1812902a615dc2bd822100721d44037875f0eee20042de839b010a203c3be8d6b002e162c67040179c760664a5394af024e005c6a182bd074652ecc2545bd80d2024cabf82e50aa60fe420e8ce10332003e00780b084430b940028069012655fc25795aa800b030403480932afe52042e181290b7a0b940a98303000a0fe4257876f04420e843ab87791a3a131c69347798252054c18183a10eae1de40cc8cdf098e33a23bcd58d0e7a5672110c09300d255fca4085c3000a0fe4305861304411dbe034957f05ca24c4a3695ba800b024c034957f290216f42e18004839706640e543a5831e58a21d0c039007600dc3cd8cc6825361146c4400585ca054c034957f008a15dc1d2876f101e115440288070ef204a400284af1a3a00e4a51806f1ad20124aca93d719f500163f684bf000a0e842df89a50a6a25ea407c0692afe38ec2638e508efb063445a476f80d255fc172875d81ae24c4add80972c610e960a984f9101e1fdc3ae80e901ce24c471d8ddb074a085cc26475d89f2205461c95ed1c75170e03480932afe0b942bb85790af60f2c932839b098212bc1fc841d0a6a07ecadd815309f230e440c8ce11a3e00dc0cc88bd00dd16f6172815300d2024cabf85770af215ec72a95b301d216f41e59265073613041fc8c388b7b0b940a98069012655fcad985c319d616f472a80e92902)) (q (ReplayFast.packedGroup 6 0x20f497f86f124e213bc25d847b0912121cba1898a80f301e41cf835f00fa01fc4be85990ade178c2c186b72836221441e9271038e263a2ccc97d0e4226e431f86250896197c39f885906d648dc4cb85898a7e5df203cc39f06be1c8403d80790082010c022807d00fe16ecb41897d134e15bc4dc84790896256c063896d284a24fc18b830722aa3fa4164873f069247322b7c04500865a0c2b745838e7226f22b7c29906be256c06392c712d90e7e1af8721007e01141cf94870e7d132e2dd85c90b7e2644a2f8b00897f266c2e4899688ab1adc16482c7279d114e020803f008a110e29a84b70873159c21144278086011436484138c5a16621afc35f12210dae2448041008a1b141b543a580f60104022807f096e494c284439f807e011429c863707ce10a21c5c56f26a50d7e39b943f00f60104022807f0d2a0d7a1b5c53109790d967dc8ecd032642521afc6a30dce142425d42e58d6212f2122c6950d4612f2110c6b10975083611683c3295d082e7dd9723212d07ee7458faf031e3e6a0e9c1511fd5072e06a87652d39068635b9524826f25cc2a1897482534c443f340d78082011427d84b681671b0c42f405b81c652cc3d387a10fd61d841c5801301650166026907920a6016402d86310c6a4a7c0e99043210e241447d80d70b0241fc208907480b7016483c805b0c5a04a409b907f039607ec7534137809a414c02c805b0c5a4a7c8219079079a19bc0d0908720ea160447d405b80923d0483c805b026e421c06b8904826f04dc0e58ea700b2162483a81fb87fa239a09bc1cb1d4e01348299079253e074c821908701ae26ec4c08581026e068483a41d384760f442d685e083970124b4f8f40826f0f341e5907f07fa41d2094d07500bb0f2c0d0405b886641fa02cc0491e82013482990791a9e3534094843703ba04dc10a400d80b200340058009000e016c164819f00ba542a06bc0d70cba416a09bd079009a414c09b85ad210e353c0248f4102520ec42d78d4d086e092c21c843320fe08dc82d867f0cba24a44c989630dc6072ca1f89c48397012402683570c8e09d4958872a826f41e402690530252353c0248f411a9a242421b412980923d04026905320f2353c6a68279086d03c60be82b92d91035e32d804d20a601247a08277046e03c414f409784d60a3a049c1452b3d019e24e84ab0d6501963018136802b00540328f51082e5a7c0338ddf01ba3402032c06500cf0dc4033406580ca019c00a803f1c5a025a032c067002a024c06b964900c9048633f80c18e5e1cfa032c15f0d5e15dc2be869900ca04bc04b96a106ca0b8a049c067002a024c032836b012f573c67980df1bb5024e00a80d72c91019e00a806900ce024c6c680df01d633b46bf80650f5649ea049c01500ce01a4b388d9680cf00540338065035d019e0338069002a009cae38d9680cf01a400a8d8d01be5a7c6764065807e15f42bd8948802b025c07180c1024256443b180151bb234d40718ddd099600141bb80d919e6018c3d580931ab1018e00283830d5a1a6425d401580d204a400a933706d634c46c28d7c802b04a404b80d900d2005410b836b19d90056094812103960304ac8876300d2018c0338065000a074c1b58d931afa32dc6c5837709960e8cb1c87ff002a08320e9c12900d20dac69841298242072c060806906e236046c986ef1b3d048609080968183025c060812181ca01a46c680e306e2376a060c0050182025c07180d919e610cc6ec83771a6a019c6f184cf073e1fc43fc80ad0eee377c03584a51a2103061b8809701c603640348ced1afe10cc03481cb042e32dc6cf8d8b1a6200141c186a10d5a15dc2bc8d9b09da133c63a981b2b31025e04b8cdf00d233340608cc501ba0482060c069199a10cc0e9409799920304663810319d2133c0028377012d030666481290181074e67080eb02430dc466940c181820e74305861308890306002837719921eac6658093820e025a034c067000a038406d8069012656ec66281cb042e33ac668843319be0ddc2ce80c119920484665810703a60e8c221959683a710cc66f8129899e33a2090c0050866337c1bb87ab198e33a4267963710d10306070809300d256ec0e58ceb01b6331410b8cd10866337c2ce812100a24f5c0604121800a15dc2bc8043136a160466740c181c2024c03480db198a085c66895bb039633ac2198cdf0b3a0014350860b0c2a1abc2bb85793036333c2c08cdb066e2af43978ded1801024e0348093125a24c204bc06300ce0302049c0db012610b46804093824259c40288cdd007e025c96e810101263522090c12900a200fc04b92dd020201a410b81cb0afa15dcb50805b00c60194002803d086607ec7238d511ba635e46db8377050e074c695818d041604843ba877b0e821e8c93b420b9a5615f42bb96a11b6e0b24abd835f1c3107ee2be80690aee5a8421981fb042e0014350860b0c2a1abc2bc8d571aaa35a4b0081d30b3a1ffc39783371ac62af43d7840706aa082a0fdc0d50afa01a42bb96a10396025c028803f25ba040421981fb0d5e1a6435086ad2e5a085c0dd8063000a0e0c30586150e5e06cc19b8407050e088468e8dc51b5a27040c682e50f461dec09095fb05920912172d5f105920b1c122ce0706be37ba110c051007e025c96e810100d2085c2be85772d42) (q (ReplayFast.packedGroup 6 0x231634a96d891871aecb5648b58d725412435c6bf10d522c635d94fa91471aeca2d489d8da25ada44dc03d2c211d8629f93ee81630b7caa2401387fa1fcc3b080b1000e004c21345bd81d216f225fc54d097d0c7e3a49247054a535c2f7831e911f525c9b8488b84021e9a41cd77d1072539204bc223278a025a43ec15302a21bd242fc3d70732178a0c3c03504ba061a427c1952bc1206e1348223272d0b9e36682e68b8300e407385c0902b205478f83bb1e3120561dc83c51e35203e0cb93bc900300d4b1147fb829a06646f492a88ff308a413496468fdb00dc06c87468f671c14158952c8f5f021404185e48f4f035432c93d28f4700d432c86e9076216e43e996d704264bc49cd813d09d91e6e1ec888e8ef300e401b8e808edf1b543aec4f12a2d1d6e04f887c8ea3088c1e2815501d61d5a395d5ef02711c96136826b231d1c767b68f6704d23df235ac44b274a14f497f882f2f61133626685a28d0300ac017818a8cf7027c337d3850315034e36682b505d102a612d80d301510d2e1a5925a8c531f649608823111614642f6870e8bff3d3c871826b21e112fe0a784c91b0d115606f80c488a7136ca63802f076510e617995de884f00f41fe83bf27b10fee9c0934d09890e9635b868e86d71314991923c86bf3d3413990e084cf3cdc7e282731fad071e30d8424806b00d41af413786a2516206bc2c721a102ce23e851880ff06640c68eae80fb1b543ad40458df617fa020cfd71dc6066487a40358c5200d405988db11f2011402086b912065abc46b4035806a242a03dc6cd24b501e61529498808b00d439c890a8087147c0c5404180f2234a01fc3550e4900d601a807d0cb61c1c97e4035808200fc0228137096e10e40208045026e12dc277803501ae115403d807f00fa18fc02186b7074a5f242dd968312f904de06b845500f600d403e86230c7e14d4458897512e604dc40d86db25c605cc1a089670cde24ca06bc0350d92035c29a84a306d625f206bd26d006a01f40208045096e035c277807f0d925f24229897c80ff00fc02289c3026d00d6a0d807d10fe48dc01a86b50d021afc03d845525a2099c1aa807f12d219bc49b403590fe48dc01a86c907f500d601a887f246e071c1fdc07b08aa099c979894d00ff01f4979863f00fd099e03e863f00f22474be88920838f21fc91b8887109a1da403e86230c7e1be403c86cd122e24fc2e494e52aba198432f83fb04ce213a01ac54b038e1b2433d926d110a20f4443884d00fa188c31f865b00f200d4490889b084e12fc36884c10cc2197c37886f305160a3422481550ead19ee0e386c90cf621fc91b8885107a01f403c92f32d66249233dc07d0c7e5f440e386c90d361a544438847129a13ec38e84e3073a256c9e5895c838f21fc91b807d0c7e01e403d81c6884f21fc91b807d0c7e01e421341c788aa071c213c92113164bcc03f41c790fe48dc03e863f00f25f4448e92f3129901f603e81c712861afc395937110fe48dc21344cb8db619ea213c079124e4bcc4b041c780f201f449386470e561b340e3807b08aa2644be8899a838f01f435b86d10d9a01e449386470e56010c02289ad26e2071c43f85bb246e5a0c39189b90a82132a03ec42700f2234c31488f911ae01f49bf887f246e4bcc46d472b92065d044724725849e1c92314c62911b519ee2a087228cdf010402186cd068e496a314c6cd0082010c063862924b62382314c34711c1178696185c78f664af22e1cfbd2032154c80e4583827e06da2b7c895109a4c7229bc63f0cc10e7e0258dc280ff1b6c391908f0a822544936895480fb0d04451407b8082011424384fb097501e62c1839f00f20d7c021804500fa01fc03d96830d921794481863f08aa23b4be8871d11d511560208045091214ac25e407b80f201ec93688ec80f701f403f85e7120623e41cf83e106be18fc9ee88eb008201141af8079073e14dc2b784ef090e12ec36685c90c521b4403d807d062e242c46d88d725ca0c1c22a8ff08adf172431f86290d721b4401f97c92a2e54142a1887710e221343a4865f26e20ff44ca84fb1e5114de39d8078888718fcbe843a58da2010402284b701ae12f4277897309121bc4b5c8974873f01e4020803f008a110c472436b8d72010402284b70a5614dc4ba89852806189c95d8973110e121c42384bb0e3a1a544bf97dd09c501e61cf88e500f215fc2b785c3074a0dac39c84be874b01e42e185bf0b7615bc1d285c70bc20d7ca12895d018e2af22f0c6cd073e01ec020804500fe517c28485df8976122429d45c79216171c46b43a580f60104022807f096e0e94284945f1331171e47980790b860d7c36885bf0b76171ca2f89008b8f506c442883d0d72236c91f88ea8b8715bc476807b0082011403f848906d6170c2e386cd097614242e6cff5249d171e1b583a50b86122447980790d72242c1af86d12836071c44284a3107a546493886f3129a0c1c49b45c380f20d7c2b785c312024bb448085c72836242a2e3c86d11b5170e476975506d6242a2b7c56f11e5072e1ce8201039515be1af80790a7e15bc48185838b0623842ccc299258d160e1af80c711b515be314863f0b92112c96a977c88f7111cb8b407986be1c8403c847b134d01e61af872100f211ee05984270e7d071e3688041008a1adca0d888510fe) (ReplayFast.packedGroup 6 0x1c846b7846a9b0f022c23c4d85811204bc6694d579aae2ae2235c46b15c535f651d8543148d35d65a5854316a935be6b7853f0a822b526b7caed0a7a2b826b5c6dd0db21b6c5f14d698dba27326a6c2a51a99359e1a8835517b92aee55d8ac29ac7308429e8c2a9ab75afc4b64d598326063c7d84d57954e0d4453e416b839a05aa6aad75903150aee0f08261004e0aea6a6c2a31795350615186dd2eed34fe02a823b011934e606a93c69a6f18fc3238a828ab3200c973874b0ab1076e0ed81fc9a6b0e1c696c6b327e6062a679c19f033a3ef2659d00b23da3c3c0cf8cb288d7150c56b446788d6119c0464cb3a01647b4659916291fb23f47639113033e3ec247ec8fd033633ca693ca0d1a4b0d5c4e44d239e0a3ff40cc911c9a3f294450e835314153476025810305e64ed2659c2c913952ffe1a989ee95ff16043a74a7195120d5c5384afd810a022c14f4afb81aa555255dca7506ae2a7a497cabb125d2be601e803b006e3b52577caef18662ffc1a88b6495df2bbc59a835717952bbe1aa835316492b960b9926085f71b7417d4ad9a20a435c1638fb0959705cc659401b803658540c5492f925e2ac255dc35506a629ca4c8d24725ce05ccb4a85150bfa2642554d38113b529fe2f686830a252766325954c903b061440e4079867601e24add15b23960b1c7f948fdb00e3fca3a7c9d90e9e2bf45548d1d15fe031c55d83490e722bec31f873b15de347c572853f198e2254448889710064b9c3a585592a062b2a2acc3e10c4a112c2ac85168e9f2aa468e8aff11fa1d3c577873d018e2aec53f895b15c929fe35b8afb1a3a2bfc47e940328a659e456c888506ae5e3c53f87a315f11d3e68f874f15c92a5615981f88e9f2aa468e8aff018e2aec29f86dd0d6e4edc92092df15b205b4bd68a9513b2508c1a088850e9e20f498f81ed2a622be268fcaa91a3a2bfc0638abb11fa256a68ecd1d0e6e2bba68ecd1d0e6a1ccc57e8afb09e25e9ca508af89a3b589c56c4323849e0d5419143f787ea0fda688c6b3096a0e0c00244c38daa211441e94570b3e130c37846658cca1ccc55846658e7619943998a9d1a220d246748733284a1ce49538b09150e1894125864115ee2bb435a86fb07c22b843d98b050ae248ecbc14d1b857205f41984d1186921ccca818ad28feb1ce45e045858d721fd441e85850de6079418182e299fb30345ee844b17fd33e67fe82c722bd199633286330692550c36182bd0e66344412f96cb072233f419882b919f133f60be8cfc9a23199431983492a861b0c15e8733065e0ccc15c96cb072233f2687ca5b14da112c51b4d07961260745694cfdaa86060467cc915006533ce7d8819d1d1933c618386d70de933be0c080328ccb1ccc332873b15ed19963998ab10e662bfc1a48739161218842e496b310ee2134a818ad30896197c332864105124b1c5434927830a249a676d2e9042920de2df883729b533a61a48527891214c4a898607030a149a670c0892819337e94f8cd524e93376120824705cd1e3e312844b0f1d336e31594f52749171e2e3978699ab1754bb54cd3af6e12e2668c6430c7e50e2587c2db2aa1198e331835306ae2c3a665c2e305660852664c81b29b9240e17981c9269e240a663c6d10a7e1c8a2acc559031e5c7218fc33d063d331607486f50de221f4a024cb78bea17c4bb8440d8c0e183c20696092c5d1d9eb1583fd0ecd32ce5db853f27e131d61118cb298730bcc09c4c35847a0b8a193c2a902e60c9a5dbc53f112e51924e2c6910641270e9b78c7493830554afb49bd87c24ad49b849bb819a073c0db49b98d8a12ea2d5c5ab24e926d60e781cd011926b637d94ec934f0e440958032934b04bc01681f6933700c44ccc9210701265e01b803d1e2e3bbc3778f12871f18d4382861d04be0e3c01949958c4651d4bc349938c5600dc01e946693231a44192498fa51a02049d0498d80760134ab787f89317051c17994b0850f0bd4b1d4035806a0a1a4c2c0352669260e01a93d692cb00d44b24981806a60fa4bfc0352ff10fde01a83f692fb00d4b214497806a125a4bdc0352d7925d601a930692e700d4b9d4873806a21ca4b6c035250123c601a88f092d300d4b9a4967806a5e7a4b1c0352f25207601a881c92c300d4934495d806a5b92365c0350d95256e01a95368a4700d42914475806a11d24aac0352cc5254601a965c929b00d4b404949806a55b24a1c03527fd24fe01a946e926f00d48f34933806a4e72498c035273524b601a93a6925300d49984927806a48c2492c03525e10fb601a83ec924300d497b4875806a21d248ec035251d00ce01a8032811b00d404648fb8c8e23ea48bcee9237e0ff48da488d8d5a223400248b183da22c4437486d8c4e1ae4a00886d25dd2446380975c921704ec0db4905850a0182481c147026516f602785bc897f0f1425f481b85f2206a007c0e1001d024e08380929203013c6dc48fb8db65a42393c53f0e4d231e35e88c6830f02940c348f98e0a4c6a479c297302523b635f961891d70f9cac548e78d6e5e5a472c3512465213e082884e81530fcc054434b8d9a0d2a229c3cf08a52386248979891b71244c0548d78d9a502a2f7c6cd280d0b8e36682e285d31b34174405980960162202c5ef0809234e0a5944c91971bdc9ed48c98452512a463c6f7283d)))) (q (q (ReplayFast.packedGroup 6 0x15dc2bf8bab190e2fc435d82a30da20c1c1388b5906ae4bcc44988990f8e1efc41e830905f60bf40f686f5044e16ec27884f50ba64b2c42581e50f0221a41674271933a1f72126c3492a86540c36187390e7618cc332824d04e22c04b32830b04b25b4c186c2952dbd0c2e5418643061a14fc663889311221f0c97383ff17322f64187830a87ff0f84289869107fe0d5c55643ff95320c24556430d97f60d5c979935506190c3e5ec835716850c365d88bfb16c20c2e1518309860e081c17d42718d8618cc1a4955f2a860944676950304e2346c0c086510516186cb6583910066014402b80710b6a4a0c21f428b8ca21c14197893f0d4a5c7a128c25904a109c6198833304e21a94308971e84e34c244bf424d8692550ca81873b0c6615dc44e88b10d0611f4138824d172625e46218307051631443ee9756851725e4b6887dd1681093613888b108fa1a0c44e86650c7e0f84312824d07fe2254aae92f305161714bc7885d26390a2e1a495430e761b0c3198308849b19941a486d104e222c423e8683113a550c39d86c30c661124227824d10ee2254979828b061324d412c82512cca1e9a145c5c52e3207b43788309061624e449d8756849b113c224866506921b44312827111621214241847d0d221a34341889d0c7e550c39d86330aee200c42689ad04960c343ff824d04a25d5c5a542518692550c31985770e0a4f0c32986a505721874b8f8924849b113c22486250da20d5c97988930f8620f4459830f049a17441458536849b09341288405007a48ba187c30b061d1ffe3688baf11fe26a44d583070fba2d7c1ab92f31186094412688930ba21d043e1883d0e8e0c3e17e81490de90c364268847089e1894bc185c52e36167ca9a82232c4a1ffc3de828e84e322c423e868d0d062274332863f0da20d24aa195030e7618cc2bb8b8112ae254c5ea8be107c218944608b252eae2fe41388449089e0c3443b8847109a26b4b8d82652a690c362e297190de20c34187875684e31714312863f0df20ffc98e889510ba216caae884510a209c4b8d48c192b21f72458c89d0e762a9c44e86650c7e1b441a495030e7618cc2bb88b1172624f41f093dd173a1f7458b83572e922254448884725ce5e0cb7694df175d22c64668447113a199431f83492a06557c37c873b0d8618cc2bb86bb05460c1c6a0854311d2112446088b1126a4f0caa196cb0d62128456b951915e124d65a58b5f11f3550cbab48b18ae2171445848c18da20d5cba4889311221f0c41e92e705fa1bd446096ec91d325e46218d1b2a86249447c93fb126a2d02466c89d0cca18fc1a495030e7618cc2bb88cd0d760c1c6a0854311d225e46218d1b2a86249447c8b412eae24d6b688c5091d319941a4955f0c7e1aec6a08543060e1b4439d83e107fe208443b88952dda07b437a971925e605b42dd84ef26124ebc5af8b4b093e5462466c89d0cca18fc1a495030e762e4c1f083ff10422254b7692f302da4c2458b489d913a19941a4863f198e224c41e8895108e22e4a8186330aee23341ef9543126a11f447481ed0b76171456648e991f223a249ac3490cca540c45c889d119a17e431f8cc711224b9c44a8847112614fc37c8515114605b449a9309162225fcbc18b9691d32e4458897832eae2e5a466c6650c7e331c44892e7117214fc28b816d0692530ca8186c30c660cc419996cb0572097c1c888e90065227633283491172540c55043458e760d24aaf85310eba1ce431986650aee227446689ff14260d1497989e90fbb550c47c8d1b12490d1618382a30cca0d2439c873b14ae1aeca818a330da21c1c18c889311221efc41e92e703da1bd4ba185bb09ee121496581e505960b3c09187dd0689227639d83492abe14c43ae95030cca22744f988b913f12276332863f0e760d24aaf85310eba540c35d889d140e28b4183853f1a82523c23e85bb0b8a28a4a2f8a30913b1aec332863f0e760d24aaf85310eba0f849ee88b9141a28ec1838a492ed22272524c3490e7622fc36186330cca550c69393c326125b2c15c818112cb0e4401948b987c218fc4b28cc68ebb1ccc5288a0b0dba291c1a48739149a390c44a8893108e20f471d89f7284a2724bc18a4b117228e427885410eba2924aaf92630a7228aa45cc8b928a1390e45c978725e628e44e48e3fa58e4f0c3d187a7052a48e271dc6bb060e293436e8a4703da5c6437a85bb149613c4bde4e39832a065c74041fb9d6607ea63ac26b18e938d61df80129c63031c5364e1b939a386c0638e309c6714fc51c4e318e662782716c38d006538ae10388e69c370ac44e74e0787da10926fac623034137c61e984789bdf540c39f4ded80660e34a434de983165fbc01942d385a64a224b2c44b07fe22522e5c96511f10ffe312884d10060ffc2e5865e9bc70aa431e8ddd8b8a130a6edd267246e0aa41a995009bb31b34bad4dd1a8624bca6e5c48709fa12ea4c2c0511309371e0ec81f69b8b053c0a981551f59370e04f80a5050507ae0a682c703d536fe01c94b68b1f163cb309604883b10742c54dbd8206565a6dcc555198a155a6d9c0872f3536c615d861c9b5f1b8c50b4dad8476078a69cc6591a7136a60b98325264e218255dcf9d2122066475a492f925e2aea0efc1df04313686b6180fe9b37281c51b83531431362e1a88a1688d7) (ReplayFast.packedGroup 6 0x5f8a614cafd1b6614225ccd02b0cba40ea5cbc5e50bba0904b994b918caa11045a1c43d07de0eca566c03d01d22b324cec04b133923fe47f90588caf528432b93c6949329247db48f985e240a20bcc17911f123a60a588e8824f40b47c2902f204e40a417882c7024d193e81995c51f6d05e60bc913520663edc3279140967f08a411790d282f319740bc4013a5460e7c00981471f5a12948864013873e012c32d8013168601840798b3f1e6212947ac4b439f6e129489e4b3f812200dc3aa950a92732cfc49c493d9d8243dc8159293127a43e20bcc17916830ee489c41db83b607f42be86b2967f0efc1e391b8962308ac1199150959b0efc9b04a499f5619747df49a9a1e21974888420da0be3fa48f091d922aa083477847ed8fda4d44b51499d809e0134825497f8fde07d402e49798aa2154c8e341d39b8a074a47ccfab21c2440411388f88637429c8d3831b2361256604896a6828705340a58143205924f60a38012926b3f747f18e871fa624d47ec4939a3860f0c8d9493582a208cc1e18012922312f4669966f0119227644e80e101d23b9a44ecec101ca43e206fc92524d5036644e8f4d01b23b0206dc0db1222039406f8e6c92233b2c06c8f5481b7038407480db1ced23feae2919b05e646a21d0d1c3074246ea47cd0f9220240ac1e3839e91d305440a28f86919b47242a891be9183171465048b38dfe1cfa458c14b2a0e070244ec0e101b639c244dc3dd0a1122661ee93cc90970acc15a895512ba0e023ffc6cd19ba49fc2f240a384b6028c14047ef80ae0f2c04647eb820e568a3e8c1df24ea0ba23c6c9110c161cba3c1ce911f16403c01b804b028a0f0c989477f8dd249d23bec14b0381075e02a81d68d87039c07591408d1b406c7df8f911fa240340758cc88d0703740718e6c8c9f0ef41cf45378e7e589c28441d792aa00cc0eb82e8889b4dcc9a898428743013c1d040af8ebe001c057440184d209b479a438981f211e2184c1071315049e0a694c1024d05e67df839f20750416318965481db093c9024093812605e42a587030dfe363c6cc853b0c2e181420084a1084a1834b4f844081271c0c38086ff0a9614dc0a580930a9e15441848e4b0a7612841fc8e2f01da35b40c681052946448c3ba8e3d0f020c146de8d4509b628e429f8a44860b150429e8a5081db024c2a883090a9e392c381854b0dfe128429d86170c0a10940bc87050132062c08880ed036d024e29b814b0e06185c30287050dfe152c72980e90aa63974732853b09420fe471b8425077e024c722889b06ee0e243f787eb0f021dfca518d770132062c0808111224604946a7819b2bbe385c18283631bf5024e1b08e53077e03a40a580591a9e040c226808102d237ec9d08d77031a1df404983052ba511366a7810300b20f3c02b8e5301d2052c38086ff0e7e11342848929033613046f28e172b2e1e1c1b19645045e37ea29bc5371ca634a42a98e5d094a399229bc54f0aa20c2472584a51a41113628484c110d251c40354361879e136c18ec15d0a110c262a88e4e82f30c2418e8e5d02f20dbc1b48e170c2e18342208dfb1c4e1c140d481ab1aee353c18d82f309e22f1a184c369063a0d8430b860d0a9a387c7088441260a06a40d58308863b152c18e87010c1a181437f83dd2cae1cfa18ec1790a964482184c643063905e630b93fb0c1a1aa434f8441260a06ac0d4817909ce130438087050dfe0c2469e8d651c460da47009857094a34640ca844c8613185c9fd860d08824c140d581a902f20c7429b836f06d20c246f545378e061c043828bf517a20da46b08a16863b1c0437f831d063634bc29b8c0f067e285a29bc2f306de357218ec7010e0a2b0a0bcc6a90d3e139c27781bb0e0a05e471385571aee20bc1b492371c2e4c7c18d8abc82f31aa434f84e7098214fc3218d3d1aca388c1b48e01063a05e42528d1882f321a40ca8783089a1e3419e8178863b1c0c354869f0e0a1bfc6148b5b17e6325c18e864e86c314dc0d48d6d0356351470e8e530e061c0430b93050c861a0c18d8e0d06c22fd40b98a1686c30bcc1b046839ca6190c6a287030e021aa43828bd11ac60be417983eb1b92505c6f946438e061c1429f863317920d5c599463386a60d54591436186c237ca29bc6170c1a1102202c6030c261092200cd9d0a9a36521ffc6cd05b21aca1a2c04d00923d2a187c30f068a08c4111917c868b0c3c8b3822723390c3e1128233045e45c2186c2c50592454a185d7cb14490c2670082f31a750bf64be83dd27c904ce11582f32ab61f243e587810f3e577409942fb82860bcc21c95ef06210b3ea13803284e31b0c31996db275d09460fd819d0fa109361a486c30e7218ccaa1824d04b20944b6996650619093612683492abe14c439d8ae3049a0d24aaf8531152209c412683450692540caaf85310cca0bec16785c505fa2cfc591878f29fe07b217ec5c51ba22a92167c6bb18962d5c5f7844b060e0a8c46192f30b76225444992cb275e200c3df81e507060b2c167819f08010bee1a495430d8618ccb65824d0692557c2988a7b0692557c24f84a104e20934298866505f65e1c979951917bd0bee33283492abe14c4a81824d04e21aec3688893107a0bec56a84f10a821bd4931830717a50bee1a488f884e309341a4955f0a621ce439d86330cca)) (q (ReplayFast.packedGroup 6 0x10ec4be9359028205a40188375061e07e40818007199208342e48cec802706846b089bb274252845c881a90cb6195439b8c290286049406a821b02021284a4f87330e4214ec285818507e210ec4be9359028205a41ba8373061e0d3c15e831b002622c449a868d0cba1e0a18dc30f06b60c6c69084090cba146678581992009102680681991e210c6e1878d57063610246648e1d25161f243f0835d04d2413417d8fcc881319742a88f2f0332408a18dca49063634621cfc2fb20650d6e0a18939073e0d6c87a439f8ece35941cf844b0aa201649ec91b6873f07243c98797104e1d542a3805886b7292487c831b97320bec4d44101834235844dd93a10caa1cbc35086a30d2a1cdc32d94a1293e0494399870109de334c12291210a121d6c0db814102d2035461483730436040423c8409082218740e1c32b04c200b433d4101861e06dc06a94a10caa1cbc12292650d461a54669875b265a1b3c0b687210636050c69383df07ce0d6c18c818b069e146408082bd03865f043af8df3199228321adcd27028626741878785038607043c987e106b633241cf88bb2e4e28b23c2c7871bea2094650835b0fca1e1440d95df1f9d245e8d18e4b21f911c62388e5d1d0e06747ea4471a1e63b040cf8faa8637195421d94a113f21cba0d0c1a10e6e54e414281252d3e25cc0da41a18caa06840d987370e661cbc0ae9547249a142434a97671bf60f9c29d42bb80a20e34238841112aa0aec21a41a18caa13bc0b3856b113649341b8836906de50fc39994a10d2a1a9435186cf024a15a48908b9106620f54bb381ab0c0e0f9c9d8853b097a0684a7481e5063629746de8a528637391418d865d1ad90c6e77491a3032e42920d0c53b145e04bc4d281011ac6297418d89d70342112c905916523c247cc84082c31315068651481a114690c6e18d89171431358e7228d631adb4334796819723f9358e6b18d6d1b1d39b61c282e698eb051c63a4e5d8332066c77041c78c12071a72dc7fb2c993946158961a935f0d8c173485590aa26bc781818f216526be0c889ae83bf49d40ef82e698af40840cc8f2c8f0f394487e445188a2315a03fc78700fe063c7434e5785e657da729c18d03323ada6f5cdeb1e7d394677481991fbd108630186130841393e301861308512a5654a929c9c5b0fb47168998859f550c68d82ce952b2a541704e4b833a3ba2722d0c523e6065c7904e438612468a71ec27322d938ee0ca90969c73255494e4e378daa1b5c3698be29c5f49d40ef82e2970b2e142258b889c4f550c0194c7585ea31d270fc2b305cd38767f481991de1359677381991fb924f60488d6491934e247d1818f1d2909467db819f1d9507ee12881fb1c723aac7c9478780fe3e5a3bdceb103323e62228d6ef1e0e06647ff443983360674748413386760d045e741258116527208fc18d031e3a62003c767000e047c0928e9920263e440258426824b230432e85511fc1047e09281991e223aa476c8ef9023e04ca003c00708a224f208fc199023e3cbc7548ef90aa2240a092ca5d118219740cc85511dd5040e0748a492526040c66490f921b2353c88488c921d1040e07489a91732012c08193110ef61e1c092843915b1380603382d71c0127e69328244935f067475d4855a2363b3c0cb9096904b3a940cc8f8e904327e452c833d143d1466187814326f237d428c8d3b0aa2173c80b8f21295e41f228cc1c90f261e6441385470a9211f428c8821104a211c96089af157a2fe442a8b5e935f18f42e297a70b3e48a44d785bc9beb452487e865d22791c96392871c94c309a41368f4a94a7294c5308df51479385e8a48f2d033a47f26cac9211b29384670b8e111f75385eb7d819d03363a52708d4c91d9d315e88f8fbf033e3b4a474c5c90b8a315a074c8e901d138360c98eca9c03058c9df4dfb82ba1424aa78cd29be70e7c80b4deb833239ea6f2d61d036d37260ec81fc9b7b188435c94e12a2d368e13e828300aa186c12b825b1331367636497f29b2b1b24bf980329b1f2a9c2258aa09adb19746b68d8e92cb25949d84d8fa332415a6bbd05d23960be48b94d6d9aba171419e8abc933326640194d65818609ac136918a9ac7230422585c917291df63be92ab294535860ae961c9a9f353c7db40d79f56035c8784a2f8c4628ba6aec5c50b9232c26a7d109058e43626a2c6bf2ffd2276027804d00923d8a3fdc3dd26191d9e01c803d006e3a3a3afc30f073e355a0e1c179028722743fd40e982863e140a38fac816b087c10d830e800f03a432d85dd03861e543cb875f000e173c1df8449016a3c5a003c755009a012c0038e9b0ece41226a0c04d009640a269ec06b2ce640fa44ec0e711391fee44e80eb01c63b2a106c20d20363c943fd9164927b03a42a8805926251b0e01c803b006e3a0a009d2930d8624f432e912f1d9640cc07180129853589c06a8c289a7734ec914439f8aa2114480f839f210924f6951889d127a43c2361d293220244cc769903b0d86004a69dc55124592e4621e83cf172134bec20874e9a5300146f38aff1b45349e8d692150cba481a690d12d0cba449268cd03305f64422446c6991119332666491d320da0bd48c54ced98065e9c6004cc99992417c178904c99930bcc17c917699430bcc17c9178990f0bcc17c90e285cb1a741724c4b8c12) (q (ReplayFast.packedGroup 6 0x402c8eb82c722c53a063348e8090971b34247884a9d7b01fc1dc822f0e393ade2a892129d6b18543578981066d3ace5bc934b18813ac685e900b03263c3a757d69f01763d4404e84409a434de49d08d209d5736640c78ce69d3f14ec25094869d373f840cc8eea904b209481b4e31944638c45094deb9bd63d6274ccc11018e2f4a652cedf1f9e06648764c2da01242ec0c98f0c97ef329461680c717ed3a3ebe58a6e9ca7394c657486d986230cc55e8bcb10da30b2744c6e92fd13a1e6568c2f018e2fea73ace871f7a3b440c990989cdf296c50fca0d018e287a327c64f04d209b4737464f8c9e39d26b3cd6704d209b47a14d679e8e09ac84f440188023f241358f3a968f2d1c6b38c189d0f3a1c7d2818f1d2d3a1e0cc818d1d793a0e1638a8c9d0319c430e48cd919a43f273dc3dd07b219fa73bc64b0889039e07390fd01c63b3a073c0e701c23ba2738d7d7193d397613e864d0426083c9e34e47800a0f0c1db8e469cb70c1c4724e53818e2ff2725c61312924b6a722c05100ae10f2478c2b3056a09844784e3d96c213145fd4e3b984e2d642628bf094ff1c3c53f870c9c6b192cb80843a9c6730c45b18c3b17f93876318974e9c370eac56c4dd784da375a706c6270e9d3806613835317e11daeb25876b2d4537ee1d580329beb188c96b94e6801f0d9c0074df387860ef48ff484b90965122175c6050c2e1092007c65b05d6003a6d8c95d2bfd3676492970e9a771fdc1d144abad3e4e840dc42eb8e3612aa116c22d04660c3c175914e820f041cacb4d2d87ce518a693cb230a7e2cba687c6ab1b6116f641e81ec80cf16f40334c5781ca38d24bdc97b249d16f634e85bc9873505c62b41d38296074a021c0a700852d060a28c38850f02841434b3f89163672588c22f1621163e120858e881b185c2064ad98c963d723cdc5670f35260e028898291c30fbc47042ef8d220bba04bc04d012d079e01d81e689031ae4240442781ca109a4cec63d302125a6374896892cf1ba44b349638d9a258a4c5c3c71681003e1b1800e91ff522c9d0472d836e5b740888032895723fc15dc6550e7d003e15d8369001e5bfa15dc00f057612ac32d898b11fe1cfc306860b0e5a38024c5c3691b1d24d63068617088923fe39f86e70e5d1e360ee81d904910e1e02e843a85770da400782bb0cb6070c0a196270e7e1c641a49703070e343c3bec9cf018e27321c3d0c5202e1df489e42bb89fa196c15d88c908f203cc0da42bb911a121c1b481b501aa0344b1381b309ba262c39f8349097a1bfc15d428f887a136c0dc41798dba27ba093d7151a7e09fa062c0dd018a04069af828e801f589c3c6865b13161cfc38c8349069a494c27f928d111a5a7c32d873f0dfe13f404f81ad0352062c01683870dd2136408087af30a6179472d87fb043e11e406a800f125e4e3a007c14301d2003c0938df2820303a4b4f80d504c202d410e8435133a050c0808d2702f22bbc0e08d3b0b9e4c4a3c6c3690cb623fc0b1928d0d9a0b5c2438163131a1e3449a48ffa4a623fa4c6c4dd036d23fe32d8487111a589c0db898b0e7e044426e88ff0dfe0d3469648ff8e0a513a456c70506522604359481b85e60bc4828464f84d63b722dec6ab0d5e380228cc46b1ade2bda224c6c929a5070646788ad018e22ba007c6c303821e543bb87990f2e2674989864f0a3216f4224800f1f96400c40d8f88801f1ddc035800f1d3d193e32788fe8a33146449790048c9f07043cc8795262616f42248ee5001e3f6a1dccb3f21a208ac878428784f24a52093c1270772439c7d88ad9050e44121dcc0e9190e193cae28fa91f4e3ed41dc898c9be740ac8788fab21ea035e06b82fa992708bc17d4c6b98d652246498ca497db031c5f64d8f869a311eaa881b291ff23fc7ee4c4398aa311c2a18c429afb482490b91ae9adb422c84d865d212526a64d491089acb551c0d843059aca296c1828a449acb35f41828e329ac747ec8658191228d355e50580c7143934f669e8d571f7606447d14d579a7a066c71d4d3d9ff6446c0c690b29a43432c80f818d228d346679590cb031e451a676d50328d9334e70d929c98af0e1410e82b305c530a6085953d0562062a5ccd6751c21294e7fd8fed05863f0a4fcc14b1fd9262e38a873e926b1cfc1a6928d2aa206ba080c7870e4a19740808df4919303ec03048bb8c421d3a458cd1b2f5a04ba3e4cf3f1cf6064c7a44785a7fa0cca3c1c3dd2daa17723bdc53b0ebf1224294475b98620cec5d9472598ae452220ac5c90e9d036620a80d88e3b1dec0c7818d1d111a363468f9f1ca6424a346c68d1ca6063c748468d9c1a3eda341cd6521f119ee6e3861c8a8f2554174451980d634f482f444d8a32449203fc07f2489105607386828813064c0ca8f0286b70b1c17d431ba19a063c796421b8d7e4c82106c3d908f1082e048844c8387232410541a18e4a1c7471e91ac820744f4080d01703323c82009c3e72755001e32a81a11ac21cdc4dd8125000e058c252810b0a124a344be932d2ece5b5c30d93f70315001e32a872f0d4252840d08d6113761cdc380865b0202001c1ec856908f21054284875b036e0f9c30e816901aa30a40e18372800f06846b089bb2742040425087670caa1cdc32d94a1293e049439984ef172203540d48c290436050c00983e726de) (ReplayFast.packedGroup 6 0x1cfc1428c33008a0ce4a81858b0e4a02f442a47258e7e011419c858b2a060a1461984a511a5162e39f80450672540c14281251866162c392955f28ba3cc2392c73f094a0a1402283392a06162c6198f4311f90116022872491a702f40fd47258e7e30cc142872511a623d40d981b52aa25a7c7d548d3850a1c944698d6528da363c42a48d3817a3eaa392c4a50e363a340fd40459f625be439f8285024a30cc02288d311ea54f40fb93a11a42492c637945d18d6172439248d3808a1cfc1428c330b1614646ac9379069a54f2022c6812df21cfc1428c330942129429c871b120a162c6ac8c6f1d96310c88a88d3148e1894320824f008a3d0464548d39a2a380c70488d319ad3ec6343873e96cb500c5f04a4796ca4c1406a80a70e5928b62988539148e5f445164fadab7a360a7d5c1c30e3607ea763c6a50229084610894ca9d1b14e405e4cf999f247426acd1fb094a33ca55dcabb1ab23b1c0c68e8c9eef1ab43508f769e473eb4761819321193b467919019033244fa691d3790e3633ce6798d2286475d2492483229d2f125c9ba861b03c533ce6798ed103363a5a7c4d69f03f538ce7198cae9bcb37940da475f8802066432740b9a70a162c05c809d0ebd1ac63588f889eef1abc4a4972c98eb3ddc8e8906b234a314c8c24c338ad230ca629c0dd18e909ce136827322dd032695780c8986730cc325816706e2226c4d89767224130ce0b38c53113630ca629d4a122420f3c62986551722518c7d2c1a90c365d4a629d121079e52840038c2f172234b406a873317f6314c5b08cab1eaa0daa619c1cf1c8a30cc8908125079e0f544b981a901a25fdc7cc83691a3530ce72281cf224204944b981a901aa493428c83d509de1cfc9d78c329f3f14c41bc4f9d830605fc24b84a11bd13e6e8568ff303263bea7ccc92513313e5e806819f1e2130ce7438bf71cde2bbcbe485c9186642fa588cc89265d08b6588822d22b208a48ce4c33991605cc6194f93866e0d3a427c0392812213a7c7c3d1297234fa116c23104591016002838308093e264a18336858f44347dd82c721b93a2e01c80371d15344634c86af0d5a3442741d1cb23ca3fcc741915a9f0f08fc0fb4f858d5e606c1744f8389e22ad27bec67d1be13db611795089eb308bc93e45db8bb617640464f5383b25a82764c0951055203e4279469101d26c6303860f0cfd25ae905916115fe48023f6c7ed018649cc764493b87ae34fa491c4170126107a435c9b1127625ac43589229e4b188ca204c898c12184433f4821809e01247a9406b904201ac1bc851880d701ac4108c8906f21ce43328d63aa062b22644c7392a060de46448d6314b63c8651d8a57145a110c5234c899cde3c848fd4821904214644938c889043322403588212612358c52d8a0d13920d5c9094821991201ac8fd816d124e20826bac921281e00ca656cf5913ad0df61be8f24991301ac6568d752c2e3b2c6448305067e34f46b280d516ca42cc0b98c8b06aa47aa6bac06b195a358c73745238a464a72656d50f0a323db2637cc6f19592d966ba8b649edb47eca87806b1ec63c868a38f21033a042cb888f2a9ecf1ae42e4863f2efa523c44a8303109a53bc1b9482193ae3d64a128ae315ae2bdc553882114f93d8e52c8a5b14763d76a018a469eb32bd41a08a929eab275c7a4caf5067e2ae2410c35711f51d6e410875b10420cfc1a08b889e872bdc55383531571189e31397369e83031c5f54f319d0e2fdc2e48e1697ab304c62a80c717a918be339837280d7543c0358ecf1ade3b548a3819d177648aa035c4730c5e01aa2e0c1490b81102e07c840a977713c44e94801af921d3a2e0c1552059082e0a8814520c1056e105920c81e709b41348f6480d711cc7a08bbb00d6543c239837302b6551c0da8d3d01e610cc1828801243e3cbc86591472456407c916804f0776054c11885c0977701ac0d9440b9ea24ff420542f9a8062eea105d08305f2464a035d50f00d611ccb7081ad1d9e082caa38e1084170c148a3922b1f06054c070820a80d701ac2398f312a761cfa798d2890e7e0c4c3cac46908da4a82035d50f1e6238447678305210a451c80f814525521e543bb806a9e6311cc7988f169e8319f439f4f3f8efa278279dc65b0e7d3cde68d80329e633cc42394f35aa8a371cb4e4f3188c61cfa797d1c9238a153c87e4ecf9e563c9c2a78ece9e5b1a8c25a4f2580ba39da790d1470336407a41ac835157d3c7e4e7835313993c6e36d86dd14113c66bdd91ea96f7188c4ef4b0db07a04cc5bd835516192efec2b8b8f067e2f0a5bdc13316f51ca65df89ff14d60cf4511456f8ade1ca278bc0f90b153c4e04293ea906f18f441b4ef9828e40d2777d2350e7d361e670948b1b0e0c5a747c2592cb1305e99493a283c34db413081e105c52f6ec2b8a0296db0f4c1e68380966f07c4171428184260a02593cbdb182d28967478a2496372db459380c7166d27ae4f58b1b16753baea7c957d0cfd1f563ea883d19e2303a564caf315c62b5c2218ac89dcf308c60e8c13088630ba772cce1251918be91a862f2a06181c3008ced2ae20e22770c63f24c13b6693a81d904fa098276ad1f72236153c8fd447388e63b542a78551244111ce8a191470a9a44f2237c47308de023276ad2270aa648aa765d5591865394e7298c309d83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc09881b88d0b22443a4946a8bdb0d4c59545e98d0a310a2c1c6b7067e51ac15486e3067e21fc1c59267098a2d7228ad2d1098f22443a494e2871721fc97f88850dee11f4b8342c1907a1aec31085c905820e2a261c341067e2e1a1f2c9d7008b01143998ad6864b13242639076808b2b5c39a8044859b2714b89413782e614542f68516808b2bcc57a832515ae04dc35b86231c6e195402293f7068e5094bd686090c36097c12e8d1b17264af44438885109a20f416686f3074a197c1818289088e0dcc0d48440859b16ec2e288c113562592022cad72a4e188c35b86f7138e0114656870b110e221442387bf107a2a9c1668baf173a18f42e2971b05db5c6417684c2859b0a8c18381ed059a16ec460811d26de14ec94c435d8b8a07b2192d4a115ad0abe31a8c72855b4fdc4a185ee826f2bd409b8ad7064a098c7a48af30c461adc58b870b110e2214423883d055a30746118bcb08fa528455e971b2b0a5c62156c6230d6e1c2c43f9267110a1c84a50858302e60ab46368be12f1e5062156c70b10fe499c97f847d01665c4c2fe83e507c620ec902895712a60d7415682af0e861f8a2c1cc63190a378c5f545158e1621fc97f81730a2e14542fe8691240911fe2b9847f10cd0c9635b813715ae0c9419f8c2f166a160c95e43258d6e0c946178b350c461c2c2c1c887108e52845e5978315790c9657986b70c461c2c443887f109a4bfc93385e911da1a441548173164a5c4ca508bf90dca239a09bc13715ae01141928c71195652841bc85829013202432f4583995217146188bfd05522d8c9438351040e534419c8c390b050c9656b9385162e0c9460e8c2f18262f2c37194a10d6e4dc455e88850c7a1714473883d09860bb4379432595ae4e1479294a106f20cfc35b870b10fe499c71e833f0d6e1c2c43f9267110e21344238885249a05b419282a9164a2fe49928a59ae361b961349534864b5d8c1908b252f1e2d7a09bcaf5026e2b5c3ad8af3162e1adcbff8885064a30745c48bcb184611f46a6942d29422af2192c75b026e2b5c57986b72ffe21fc97f8885162e2d2c0b98325173a2e0436a847d01660aa4372432590fe499c97f88851a9a0c942fb85fd14b202cca508c6c96971d6c35b97ff110a20f456b8ba717d60c1cb8c94a1190917a647681730bd248145a585fd016523b65aa84c517d517a612784c5240a05cc5f5413795ae1d6c1bc94a111da17a45c98c2f19562ec45b0813717f52e4e320863d16bd2c5e37b86fd1861296641e86bb0b8a07b42618be091db4e144768b8917662e4c58b836b170123b6a5093850d7635346458b3516962d845b18b5f0dfa23b42e28a589917322c6178cab17f63c9409b4c8b9a9a1aec6458bcb2f2a2af2645cc8b19524a1c5fe4c8b8dfa1aec4768f25026e22145f08ddd17f10c8e1aa832291971c14b2f938704ba5a7c6f645f98d7e0d0438588cb10fe17e4b844ad795ae2bda4bac2590c9a0a649ca897498d7122ca074c55871a071a56bcac918aa52a4a1297ad15ae05b453e864718d531be362853127d1315663787391592543462a4c73873231ca62acaf515c62b5c62a8a9298e71b24b6545cb87ce172a637cc6f0e7e2b241a48d6298df2b24674873e98d749845714c558d7e5d82621c1731b5217dc93045fb8dfa17ea619c47d2f512d963508d1095932ae45168af694b3130c4424a478af22bec2c99791075a06fa51dd37f0e9d28b60638aa690c7188c35b863f2ffe54a44438885108e20f42e28863098e1bc23f3d55109751c7619f94e68b074644264918c86f303549c28361a49a5e44b8b817f19c20f34b338582837f2584a3d41af8e3a3c8a04ec1b3036a551c7c44045808a001c39a8af2808b027439c8044813b02740d78a591476296c9268f5c835f02747b181851cdd02760d78379186628b4619804506f202720d7c367008a1ce43f38379008a30cc04e81af1d3e5cf20d7cc3306f21f9c0228285024a14ec0e1871f02c6226c4be8e34813b0a1405e969f24f20274be68125035e05741b0846f037d28b60fd84a510a91f9e1bc924c88d71adca90946a86f3011439c846b050a4e8402297cd18660de40be8181030a550c01989211d3e3844a9e816327ee142430d938a88d7011439c8379068e0cacbe689810e0a01143f3965f06f206140b6846b18e632bc6458c5512931adc23e89bc88d70de40c2953d050a30cc2358d208fcf061414293a11d3d162e65b926086f32bdc2c5950f06f11c969dc87888cf71eec3f3458b894a12842518045050a5f340928c3309de162c9d094870a761c0c4a4851f15ee3d24368867b1ca61adca358885107a1bc437a85bb06065dac54a467b9e9219ec3928ab88cf718b4bb584130cce19ea392caf50da21adca358627110a00fc41e86f506065d9453e437986f2031c7298b6517d5162e2508045050a4e84a43834f06720114be68c330a761c0c4a4872515ee162c55c472589421264251841319aa1bac6ec458b8b165e441b097448b17394c0638627007e2c921bccc1d1862500c61140ed854a03b2022c73f008a296c1bc8349008a39ba1bcca57147618fc516950306f23c82022c73f008a162c39288d386924962392c58b008a1cfc1428c33094a3eac38d87848b1730cc142873f008a162c29c8185159219922c5d3a106921b1ca9e8e10808b) (ReplayFast.packedGroup 6 0xbba10dc7bf0a8254341a7838b09e2086c2fb870d867e2a2a10dc3f10f7e152c39f91f90c9623b4155821a871754341a783f10f7e15042a589ab0e7e192c47682ab09e247e410dc1252ece26d46ac40ed84362a7433283610f7e1b5435d891301da2bb210dca9d01da086c5768b0b07162b0a10dc7bf0436101c38285eb2632597c386825f1a36232a3eac53d103e20cc579470d92ca5a3c2dd86bb24e221c43a4870d1615086e07687bf04361f545d68b9b0d6a1fd2489cac30bf711f42fd47d58cca1ce43ea45fb854a17ea3eac6bb06c21b543ea82a512262bb22fdc1730bf5086e3df80ed12ca2bb429e821a95e72bccac040eda70a1a1c0764361a7062b0a076ca9d12ca03b4926816d0d762b4c325950d07e21c0c2038b0b158618ac15292050496093c30e8a8705322bea076d50d0f7e152c1b080ec80fb1ae403e4b17907a33c23a1c74316752c5635d84f10a821b6ca118831110a155441e84472e5e49c257ac5592ef91f566158c3f0d6a3062076cbbf0f7e49340b687d519021adc5d28c7f18422d4c31180ec8fab2efc57a8c4117862de415284f10d761f54bb14af595ea2e3c5cd8b1d06d62e0a57ad4230d7e221443f883d24ce2bd4152976309e233c45974af58d7e13c46788bd08bd717ac3df4af3831e155a56bc6471509296613580c4938b0a94621495392a62b7a2fbc9ab0bee2e324d5c33b06822b022acc8951122156444b436181aa0d8210dc21b1539259658583411539086e585821b15a5255e1368786922705cc23e85fb8bf65602487d551038523b602880571ced230e5ae8c99040e2fd2445c0bb2bf202f2157c029055d219e87e90a5031e3ba2431cfed221a066477a47bf87ca1cec06646df9dda3f9488145b9836655447d5435d96ae2c8c5ac835d162903361f2873700330f9419380cd003110ee56f97d115a103360e896dd068e346c9fb825f04ba00cc30d86150c220ac4a1297fd019a1bac15640cdadba0eb42dc85b5088a10ec35180cd2cd20e042538373062a4c52155c64b2d3e4e1c75742a78ae219144d64019864e0f9400c873d054e2c2ca8693932a1a0aaa2fccbf3192e11fe35d979485572a6c36882ab16a22cb45ad8b7508fa150cbbd82a30d76510a155c2ab15d50bfe1838be68557191c56f8aaf08fa150c84783571c4a0aaa153c2a705950aae451889282e3222c17f4019864e0f940b8873d0596006466882ab08fe500c5d086b716265ed45cf447f8d7e508cbb08887110a21fc423884d246e33446b592cf08fe17465908b4f2f1e2d3223fd2f317ca2f8c3118a5885570f9439e832705960064a8682ab162a2dfc5d58ba90b8a3742155c34105562d644338b4885571afc1a086d108fe0aac2e2886311862f7a23fcc9517de0d5cba342cba58e1e9c1b3829505950066193950d15da006458e8bbd170638ac5e04019a846221c423801918fe2d4c5f4978318f5006623e9423110a1afc37b80190dbe11fa00cc2a30032303223fc01919790b2e91c93c282e30f9419381710e7a5434155cadd0d6e2c24bb08ae882e30f9419382a702e229e431189530d6e1c2c43f923715464bcc57042a783a25b7407880d50f4e5b3410981810e5a0eb406f4171864e23b400cc6b70c464aec442883d2ec21b5400c86f3153a0c1c55840198d6e188c95d888510fe5d842e885c90f7e11f436a86b70dee2a74489890f15620d0415183070bf20aac23f82a7059605c400c48edaa1a29ec31186b711da1c2c43f9237154a4bcc576468ba6de1a2a4a9c341151d23ee57588ed86822a42384c7090e4521d61278a829077031c55047e38b9236f23ecc0c717e10c9e1f2873b064d11de0638aa2864f11dc1938ac08e3b37445e7445389de5f22193c3e50e6e0c9a140c25705010ece1d984530d0206c2193c3e508ee0c9a345cd5d2ded18a69a48eb28bef0cec54d458392c221d228dc6a309750c9e19386592dd6035493681d12f5e5d1475796dd2df21a04088872d124a370c982829508ce055c1b385611c210c9e193851b0a6a4c0c230926d03a215b439e84ef0b0605cc2fb8629181e32fcbc68cc08c530d5461d8c0b27ce300a2fbcb7916a22dac5ba85432f91160e64f8b5b1922326c1aa93e68a370c9c23085350ca2495447580d12ca60e0c2308535260649b40e8856d0e7a13bc2fb81730b06146c3a14583990232e466086d51169146e61d9485181622d46014327a4da0c9c3a18b78864f093c2fb85831902303c759851b064d160e06385828bef5f5464f451b8fb2208c0b9851b186631822c1cbe7181e2cb45f9835502e623ea23bc3e50e6e1f8c23b8b0908ee0f945618ae124da07442c180d50cb25ebc0db96dd02da0444b7c818b124a370c9828289088e2ac419f8aed08fa18a46fa85f71075160e345926d0b051a2e93681d117ea11f49368bf502e62cbc19f94e70c52221443f9763107a4bfc34596ed17ba11849818535180a5f7c2b6447787ca1c7423b926d11d911de23b80c717c917b61aa85ec88ef49b435b833f08ee5d845f8471d87ca1c7455a86b72ec249b455b471d92a60cfc38e887f1bb62a8a4a9d26d0d6e18fc572833f08ee2a92476cc1f2806309a460c6d30395167e42381cb8c7a1714b8d81cb0b3d219e36d886316ad0e2e35b86d5054a0e2ca1147e38e7a0f923a1c0c716591b9636897488dc7)) (q (ReplayFast.packedGroup 6 0x1cc18b430d861a0e146b3819508010c363b7826d05870c347e082c31fcd1dbe3b782c505863cca3b7cf45032a3ce2398cf7120ca314c8bf46db84da3d7a2f5d0af1fee064c77f42a59fee17ac152468b848207da2fdcff903323c022fccc53230117ae0cc8efe8bd3589c04e459f9c224e3c6f5836712ad13362e285c916cd11fe88781991ded11deaa883e3894a139a1d9d10b1fd60664779438b878a1d5a1bcc54f0a9a445a1aed5432df1025e06e8096868345a47b54325a16a3ff40c98f048643064c7fd42ff82be4efa177c2a5088e11cc38d911d0a9a4462152d13d0e36445a076d1f50aa64472066d4551106210c266409d81da1ccc076809d019a2e8c5be87350d6e1b5ca508ba1257a2e7c44388e7108e081c0e58b12819b02740768a9b29421cd40668a9909e25e9c54b4133898a4c8ca35409d81da1cd4a50943f0d9e02740998c7d17ce0bfc63c86bb2da25c645a8859f10ed04ce39a94a1287e02743679423110e211c09982ef054a2b740e58ada854b254c1ae82a502e62f7c5a48c67250e31a2177d4a1287e1a8c4a980cd0a9651ec0b68379054904ce39a94a12846221441e86bf013a033409982ef15ba2a8c18381ed2d665c642dd89c285df54342a5853b064104ce277800719e22f9204ed43f0d9e528439a80cd0a960d044d5809d0266035419281252f9a0a144b98b91120a0f641d9980e813b0274a1f86a3294203342a5947b02da0de44d5938505de11dc61e42ef93560f8c560409d93560d3ca1f86cf294203342a582ef0266035419281252f9a0a144b997451ac20272192c0d5069e50fc3518695294203342a583250a760f9c96c96e3081e00bc34084bb2a820272192c4b5097247ec8fb92652aa20c92177c0cd287e1a8ca50854b28f605b41bc9423135613c41c582ef15790d062f4834108fd17a6a5082cb2a1a50fc3678735019a13c435d85e90a7a17ac2e8927110e221bc43c92e70ffa1d2cac084d30aae05b409881bb036517ae066853d08fa1bec278950d0e6a152c32a853b1d5e0c847308f2b000e1f544518c0a8ba316ec345447fa9421cd406686bf2846221441e847f09e249c467885bb26de2ab427897a70ede300223fd423110a20f435f950d0e6a03342a5853b064213bc0038cf117b2336c5f84321a87e1a8c34a94a10e6a152c32a84b509724994aa889bb1be2518c2398fa508790a9635f9423110a21fc933835d054a5d8c2e8832086bb2af45988bc71c56307a099c13308fe0d7435d85fb0bd32d6c2fc8c9a88ff2af42f48c3d167611fc5e745e989e20bba1aec6bf284617ec442887f107a499c1ae8e3b098a2fbc2ccc4f12f4d04ce1a08729067627ac099847f157911de6058b751cb632ea1f1c2a507c621dc438884d248e5d8c5b88b450b8a1e3a1f1c6bb09e233c493885c5180d0e2e35d84f1054a221443f883d24ce33c493897631652171459542ef8d76508cbd38885162e2f3215fc4f102df1aec67840cd87ca1cc406640ed81da05bc39c87bf15c21a1c15f8d6f15aa2b74bbe88912a060ce41a4899115690afe3438ae10f7e35bc56a8add04372bd4562416f81da2a3c2f580ed02de2b844a987bf1ade2b5456f86d1286a4b8c0b98647156a166453c41918da21adc2f0416f81da2b84a868477156903b6076821b02de1ce43df8687057e0ce42a086db05de11f49fa84f1105e155c2aa8191088e3b849308861106a251c323881f2a86346c58c880d124a5facb8742ef95220afe39c833b05de1b6c2a0847d27ea21bc41786f909e21aec15f42ef8a822adc57484f1049a20020b7c21b0e7205bc3df80ed04361a1c2a086db152211f49fa882f10de13c42ab855505de0fe4bf8838b171625144a085e919890e2e31f8ae515150bbe3df80ed0db6086c343816f1522150423e93f5105e13c42aa854b05de2a6431f8ae517090bbe2a084f1049a2a64be49263172905be10d873902dd01e655b807914f505be3df80ed04360bbc35d84f10a821b6c1c583f90fb211f44e2816f27ea25c44b783e28fb31efc343843b0d7613c42a086db2f0e5f24449883d0de216ec9b7858b97da30921c5c7bf01da086c17786bb0d0e0e2c4e28abf02df1b6c278854108fa4fd443786f1105e15541e386f50b8a05ba1c5c38b08771f64613438b89e215049318e9885df1ce412683490d0e540c35d84f10a821b6c177847d27ea21bc6788aad0a8213c436d847d27ea20bc2aa886f0de20f1c2ab81bb0dea216445d92f902dd0bbe57497c924c6312210dc0ed04360bbc54d940315210bbe076821b0f7e150436d86f909e21aec177834115d611f49fa882f10de0afe2ab86f503220afc2c542ef871603b43df821b05de17aa1f1c82f10de36e2177c6bb0db60bbc57585fb15810bbe32585410db6500c17780d50532555458a438b8e0a03b435d87bf09e2086c2a086db0bd6196c325859907160fe41f393190c623ad430e825f04ba0f8c21d847d27ea21bc37885bb1c3a5a3c60b8d1b1bd910ee4cf89a116b6191c3918893112e20f43a58db887c71c141f3864b26323ad4318861d04ba097c35d84f10db6508c58a8885274620f4a4386f10b760e34b478f368717150436d838b28062b5c21d438b95d60bbea11887f246e1c8c3238a7a82df150436d847d27ea20bc2ab81bd0c7e5e1c77093dd2eee224c0b783e3101a) (q (ReplayFast.packedGroup 6 0x27426087dd04f6121c25d818d0b821a54364876d0f72138c98586df066e17e414988cb0cba09b4800437592ba087219bc337052217e219bc455119509ee3ee81ad0a9613040f183450e5a01bc1ba881909f244c476684272275047e0d6809d023e12b426f843c845b17ac20a95f31f0107ae1e383c50bd6256479441e983c61cb41bd843c823f152c0e9814303921e5c0d6809d0d86130424384bb0d2a1b24271811f261608b42e0818d12721e0c226819304da1c320c6c813031a1d520c9c1c90f321eec3cb88130522064c3c185cf24360f0491241939cfe063627c80490bd5047eb6e81e3126d002e03c814304325b7404e83190bd21cfc2af854b098206ccbfb81b5027a04ecaa886c303f61a3455d807f06c6074c0d78ebd0f5a0cdc1eb827b090e047c8a28365071613e4005881710221e944168777031a5ebc10e418da28a01fc346859b0dd2138c02e857f031a07a47d3418d832607ac2e990de823f07243cb8813023e13e40c68e93031e3e8208fc3c7078a047c864418d8332063475c427b9d6a0fb420d827a866f152c18c8143036655443468abb00fe1eb404e813d2fee121c25d86950d3a138cb648337043a097c4ae47ad8d8620d475f804d05e20d643f287e10f5a5a143fc90da906b072444187930fc20d6213dc705106a096413d861c87af0f5c69f88f327bd0d6613482f106b1220e4418e85031e3e52441c199031a3ab241ad7570439064e6b6865d03263b4a400c8130eaa13e402680491ec91f763ee913b078244ba3eec3c5077e44c23c1c3c511051c362f586ef1f011b7e89d86ef228117e687d86ef220117060e983b3082a01243ab838b0782476220ace731e7206647a741d383a63714451435b8dd2121c271428f851e240c7c681991d450a3e7dc90db06b640d210cc079013a0a3c09e82192d3e5c440da421980f20d3c14795510bd21cfc2af84bf013a04ec029854b03f606b4b7c80db0b820dccb458415125a130424397a50431105603c834f051e554425f81fb0bd2027409d81ad027a17041b986df0e7e157c2fd804300a64fec20a45f7890e1b2469a45c1aaa223f41b694bb0b1f09f449744bf8bee26ac38642198d8617ec36f814f082a24b414a83b5043213e441988130eae1e5c11582250392433a20acafd0dde253422843618a6a5b0a192c1530b810a3e2f4834f00f25d640d9818b021606dcb4f88fd2e8a24ba03cc0790bd2159439f83690237540ca3940798bd2159439f871306d2073c04e811b2d2601842f485650e7e01e4126811b034e0da404e9503051e128402e84e4851f027408d81a706d201e4aa1817d03020c942f485650e7e0dc4389871706de0a3a19dc8e100650c963748db0851f5a4c04e8dcb2a8609340fe8b97051e015459e87dd04390a3e1248e45136901e608d96930bd2159439f871306d2073c04e807900c3121ca8180611be212ea03cc07906e25dba03cc11b0bd2159439f87130e2e0da41b8836f039e073404e832509420d8414796f92d9607f4b4986ff090e540c27e833b00f2006c12486cf0f0615e469a436182365be42f485650e7e1c5c389832509425b2c0fe84ef06d20dc41b796f9034e06a4b4985e90e7e1bfc0dd809d090e540c741833b0bf25d5c400433badf22cf410e86e91a690c9604e836f0236069c27296f903525a4c2f485650e7e1c4c38b86ff06d20dc40dd84872a0612ec0318d3500ba1b3c37488c5064a20d4497828f00f2163c7cb8d7d0676171455e428faee62ae203cc92f106a01e4548836106760a3a1b0d20908962a3203cc3611d8214fc03c43258bf231d41868ff323d212fc832430d95de1534400428f8a7e2e3a08dc11b035602742f485650e7e0da4a81830d11920a3a186c3690bd2159439f9503013a121c08d95510e2612ec186824d06620174952430d8aca073c1b485e90e7e540c08d95510e26027424384bb1be20dc4bb78565039e0da42f4873f2a06046caa88713013a121c25d8df103560dc41b78325106a24bc75896fd082a0cec4898b850a9a0c3459a4325864a2bbc7cd4415a00e065485c411baa720da404e811b0942105447082ce882b046c25085e90aca1cfc38b87132a72027427e89b522960da425281b9090e03544978f9b106a0fac7cd8783082a3e5a400caef120a334492b86331822112c700411b813a07340e7836f06e20da42f485650e7e1bfc38b81b9090e1c4c27386a50662046caa0802d004e2002489d0b7032e3c2a482cb4715de33f42258c3f06a22dda400c09d090e139c27285e90aca1cfc35086ff0e2e035440048f99d0e14fc700480184c210da08dc09d090e139c35283310dd21a84272839d037254e42f484bb02360dec3f7843701aa0344019878d0b7624bc7cd8eb106762af4970836086770cec40048a39146442a465cf4d0cba3d6a451c14d02a23ee22f5ce790bd63d5a441c3bf078e487243cc385255a4b1243bc8691d3a0664815486f87820f2490d45fb8bf64462177ccf305de15442a68ecd033e3ee2400ca9d152614fc54845eb83323cf2177c2ef0aa647c2192c5eb064a15348588f0103263fe20a7c8011f5e053c88c4833809a01247af480182a6052c7fc47fd91fe0dca3facbb51702031c5c447d991f240b221cc92f12d50a961528251887209423eacd5f1b0517e68e69067234217e47b9476f80ea) (ReplayFast.packedGroup 6 0x4a401c8c471a7900e60948001007254f40378e10807300e40948061000217a404e806f1c225544946873f0112121caaf95030d8a36cc25a839b00ba1a0427486a5278500e600080390252384403c8854825300e403085e902520504a9e85b90e7d0636894818f1e19050609495510072018400085e9013a1cfc37f87150e320d240a081b282c33c9c0c791428283121c25a8b65251a042c34096f90112021c03981f72d9e0e6c2fb86e9248504a601c8061000217a404e8129001e1cfc1b18349026b4e3c431937911f250cc606412980c200042f4809d01e74bec39f403980c200042f4806f007234f439f80d7aa06222a037c0610bd21cfc01c806e80f34a241b9403980c217a439f809d06925a7c01c40618002027427d856c808313649bd4003a06e0b1c8868fbb05f644a2000c5e9013a01e400085610e7e1c6c389800301ae010407e95031dca0182036c06d036d035e04e8fab2aa212940d8806d88661392020c0010ac217a439f871b00f2540c6c383728007105c1c495c72af23384013812f1b95000603c85e9013a000438d87130e76000c06b96dd0b72010425282a51a4623f403684872a0613fc27e892d15de04a42a881ad07d60c32036c00100f2000c020871b0b725b7404e95431a36060407980328083000403c80030b721c6c2f4804100da03deaa8810b1aa901b639d82a511fa0bbc7a14041800201e400180d70b725b7439d871b013a0934aa18d1b030200cc498806d251a010423b40d78006000403c85b901ee000c000873b0e3601e42f480d725120a94691813508e223f4b5284512a06197447c8d06826b23f4177976f15dd04a637f8487087a36ac26c8d3481ef000c000873b0e3601e404e824d2a86346cb6e83730b7205840c08931006601b4079c4a111c101b638d82a505de26e41bd84e30dd2177465184508007000438d8079013a000c03696dd01ee550c68d87850132107419d40d780f2000438d837280df540cb614003813a01e4000871b000601b6676803880bf153487d4039836e06d409e971080071ff41b9948b0f09000603c85e900060002005d69f036d00263c1886f244a0f0c90c40038e7e5a7c1b081b480030864004800106ce08f400540018012086418c85e90e7e157c2a58079013a13040a1806d2a8a0004aa8930103661ba494684af0112021c0a085e5061e265c0018d41228a1d1c3ab87e1221643ac893835921f5000e18781c90f261e643c087e10072017c49c8cc90272417c826835920d9000610c800900da17a439f855f00f20004001406d86c603ca005d54303ed000e0db809d09ca152c00581432dba3ad4382831909820dcc0e9832b2a8a01b418780030ef235048a2806f0e8e201c3c087e10252035c20a813507f201742c88436826b1de40a1845d149226a443b827b0835035e22690f906b24422001c1d303921e4c3c080030072035c6648139066d00e60e48797031a1d52001c039006e000c09a8e7c831b0134025904520aa1bbc827406d813a01b420a4129a05221a47d4405f80be59141e291db20e62d0490140018012086403c800106e603ceaa18f868003086404e800900f217a439f854b0abe002c0d6887902865b7475a8705063213041b1832903a604a444e8193061e00043bc914507ae1d543b687e501e606343778f4f0bfe1fb2000c30f113a074c0a181c90f261e5c3cc935100021d540f58815074224f41164001807200dc0008e6b2d4e3a420c9c09d06b601b4a7e82410bca16346e5412983a603fc04e813b02861304a8a84df061e12b43b38129068a4514037874707ae20649a884f901e5063680090ef06b24442079c5eb224e44ec0798454825312b43b380ff2a2a0c3c0e9814303921e5c04e84c1100224e43af81928017050c18c97f700fe2aec7c3954503ee1a2c0e981af043e20d43bc91451d7e01340948358801308642f4873f013a00241b38d1b00165544980812f00831a94043808127860a7a005c21900120d9c68d954300f25b742f4873f0abe02740fd81810066047c03c800906ce07ec0d6843d00f200241b381fb013a086468d95432dba06046fd4009843201e4b6e8eb5013a1c142f4873f0abe002c004955125124a3498084e5036e14d425784b106e6022404386e9065617942cb8639086d002610c800b030205f403c96dd013a17a439f855f00120d8caa180330082047e1d584e48083086400580790bd21cfc2af800906c606b4020832f0c22186c22040418bd201e439f855f0432002c0048363013a0604b6e95430d4a24da004c6c3030205f40a196dd1d6a0274382854b0982074c1b9832b0652047c272841506f600cc0f1818d26021ba4ba280b503d24514004880510520ecc22d828f149201044d443b3813a1304768844d1a9e29c42a4428f8286116c52489a90cba106a0f4c1d303921e4c3cb878100120ee406bc3c7078a40040f48b410765002640981d30d861d5427c804b00120ecc147906e8083010406b902a8837400468e903a882b121cb2793008773113419b8b4110d23fa219bc1e9079241ea13dc65d08b907a675481991f2106367c785ad0f5d047e0e986c30286152c04e84c1027606b407f811f077209ec0f4893b228a0f5c256818d09be1db43dc88210eae0ecc2f59127227609b419b43d78bf243c213dc3b9035a074c36181430a96)))) (q (q (ReplayFast.packedGroup 6 0x468c7ba8f03061b08bc6eb42c7835e0004007809d01220a941b49809034e06a40e781cd0cb60b1c27e801b043e12fc8d18f751bae3c0a177c09d0002003c152834f1c2105360a6815113f10536886814d1f750b1e0379410854b5544b49928d021654f44c7848700e6139403784e7265612d434f86a10c965cf402e862d2cda5de4019825d30290a7e27f816a81ef1d7c7a540ed8e862de2048c09d053e0da404880ed035603ca076c3310d4a0ccc12f953901ed02460d7829f06d20dbc00780010cb60a3c0769551035630b4b7987c9045e3b2441580911d7503b6007829f06de0da40d7828f00021cf432d85e9013a13040768263097e468c8348f0323d608bc179814701c61c9409c40ed81da24bc8f5428fa39e42ac0cb8ef481db2efc3ad80ed051e14fc909429f801e06cc0da969f121d0a3e2618e7084ff11fc7f741bf921208742be8e808327121c274400f813a000439e873904fe14ec0df8055001e493c0d48193265e07744bd427f8002003c0e681cf035e06fc31884632e7224ec70e41bfaea2064e0c9800f00021cf439c81bf0a76027400086670cee493c0d4954c83a71b4c60441bf8002003c0df81a9270d06fe007800106d206bc0c98677013a19b439c85e92632386cb9c82cf095e24bc25f8f9a8327003c1b780010e7a1ce404e81d30352064c29d8703091e147c32588ed1cee0eac4ec8e4b037e0f34338861d0f1a26d213dc2690db508b68e58731233d03b60768b0c83ef0bc482941dba2fe467c1358f70835f0aac00040ed860e198a01cc2691a4d003e01c8c47001d01fe8f8837901d9003e0078039249e0272007c0010072027439e87390a76003c56c84db0365003e000873d0e7214ec0ed8677007207dc03f81fb02860d8c0d7800f069d08662a8854d06c9003e1178abb0cb60c64bfb897527be003c13483590cf60a420fbc039013a493c00081db0cce1cf439c809d0a76121c031952b0d2e1b2420f809d090e4ff404280832a32178a0f5c7391d3d076e01c81d3813a493c000873d0e72016e70e853a807300e4a86805b2512000439c834f06e5016e000805b0cda19dc33385bb0e72074c0f580390a3e54340b6834f03b65a941b941db80021ce4a86834f19e612fc381873d0bd2018c2fd861d06f2092c3fa8e5317aa353435d946b0c56481444285bd1795053e02b837b12c1016e00081d303d600e428f809d2a1a123c381805b029e076cb6e8e4b1d02095c7ce843326d5076e00081d30072147c0f5805b029e128c0bf809d2a1a1c0c0ed80552aa6392ca2489091d01076e00080390e060274247851f00b61ce40e981eb029e128c33884a12762076ca86834f08a212fc77e866908e2060c2f4883f03ee0dcc3b788fd1c9609a46878b1b2d6a16fc2c084dd207a2ca20fbcedb1f8e066487241db9b92076c3508e80829f00043388669013a54340c1848f0e06018c740814f04ae5b744bd414f80021ce425f834f08a211c432d809d04c24db401881dd2ebe3bac25d806f035a03640fb405b83d6000439c809d007254341a7847108a208c467984bf0cb613040a18c8900b6098c326827f05220dcc3dc8239102658d42fd814f07920de427c405b82da00e4381809d2a1a05fc28f81d300021ce40f5834f097e114423882310286086425184a12ed608b4679805b00aa554c72580411c69016e0008739069e114425f8efd08e217a41b9952f0872154488a805a845b00042f4809d0e7a1ce425f97b903d10866745809d19e65434000873d0e7217a426085fb029e0f241bc8aef10d61d5a0fbc2310ece3bf40a78833078649f20f5d6710072074c000946d13b107a63fa8d4d15de38cc4368bf70d72189c9f141d3a70a00e20c9ce1d000100e6000873d0e7214ec01c84af131e521a02dd0e521aa016c76240398326000439c873d007214ecb528e1c8327027400087390e7a00e4250853b0326521a0d8cf15033240420c9c4a3090e5a7c1b9898d069e4e8403888ac828318c44d884248073027400087390e7a121c29d81410072139c03786e909760e4c1cc8e1d2c1e0dca0bdc1ad270d050600087390e7a018c29d809d090e00e4273869f2cbe0cac1a74039835a000439e8739270e14ea000c001013a00e4929413586e20d9c0d9955103f500e601c80010bd214c439f4039813a05ec000400f91063afa000c039001e057c0978023005a027424396932aa200042f4836f06e20da40e883eb03721cfc06a955f043a07f42ee8249136a04a627e83a709c903deaa18d1b018903cea9c82cf06660eac3b240c5806624c4bd94039818a000400785e900720da439f955f013a121c27e9503246a1b14b3386010c0e0e1c25e40c5813a000401c85e901e501e621196e72d3e4952037c6950d36139a030cf03064242ca01cc1d1001f003c6238001001e00e4b4f81c2807306d4007c00f013a00e4a9e806e801f00e400780011c2217a40308f1708323bba030c4611e2d003e2f480610e7e0d2407b85e900c21cfc1a4809d00725b841b1800100f2003c09a40798bd2018439f8715013a0004a084061807202742b3806100df55440364061813a000401c856700c25b841b3878706c6218c11796dd0e760d3c3828329130201bc27281ad1bd6167c062406f813a137ca5a4061813a00e434d85670d2a138c1e680012e560eaca0940398002) (ReplayFast.packedGroup 6 0x5c3578063002200d400680490e660dbc29886a1095a0b8c001851880c7004439c80110e36018c216805b009200d400283830c0615f405780db288a022c041853908f1036e00283830aee34bc1bf95e8815f15146cf8ceb2f023862031c05b0092003401a860b0c0619fcad685451b3e005c70c8153069e0674ab08cea80b712940064049ab92004200bc71b0023003401a83b3002e01240f4400d801a0dc4008805b01b610e435780db05d2000420e405bab92004402d80db08721abc06d82e90c2a107419784be80b7005c0ac8405006a1a647bb853a802f00d4350860b0c06062419a812080230da4006c00d002e004416783ca802f00342bb857d2d4200444df86af05d200141c185792cea10b41cd89b306da345c4fd89fd115616fc20d401186ce0036002803d0aee018c02d8417059e038c06d83d71a5210e43a7800d0786005c1bf85810cb6333c686829302961edc0579592801b36dc6958ceb18ee08a4006814b002236fa20ec5770e9e15e44e589db0b7e31da20bc05b06e6016c03180db00b6018c30586af0c060f5c174842d00d219fc47f839b2b1a38646958d7918ee5f0a02dc6991eee00d438d806300b60ece350860b0181062607c841680c7062419a86af0afa15dcbfd82e9059e00141c185790d32018c3c583b2866b15e42bb82ab0bb9062638d8159006a184c35685770af21074202853b0a52018c0c483dd3002583c1208334883b1c6cc1786af083a4e841b182e708a110762bb857d2ff5105e01a8417017214ea20dce191b3e37f46db8d2b1af201a420e822b109d0f2ec0d8f8506da0ece68b89ca871305a44c241538c06182c33f80052b1a379c72a8e5f2b66227c0a988bd15990dfe2bb85790e9e16fc2e48b00869f5794ae5854481b71abc2bb857d01b607f219ac6af069d00d62b0855f0069036e213929c806b159401a80db07660dfc30a86af066a0e2439b877d080d0ee60028e5518ae33aa1d9c0db006a018c1d3841b0a960e24c2e873d2b1a397c6bc8e690fd635420a4c405000a0e0c2bb857919b211dc70c88e918b1036e29a84b080931a647bb40358a9615dc2bc814900c6107c01a8b0f2aa2023c16f83cb0f56036c1dc95d92a8e1304024933726ed01261e2841b08aa0ecc0248cf48767106c002803d0e8e1d5c9a883b288ab001401e8e5f1a0a01243ab43b98f56036c16f8b0f078a106c2a58005007a0e0c2bb83b930ba34bc0e487970eaa1fcc024959b19fe1bbc68243cb8c2a0f2a20fc06303660e9e3d58daa86ff260c6d5414980c655841b3892b08aa0d8c25883f90d5a1a8427381490772107c20d854b000a00f430586af0d4e15e42bd8699275258cc1bf808b2b120e9c3a394bd19ee1e046c68d431c9251f408344b1a8da36aa256c0050aee39a457f8db488ff15dc3a74477800a369c2c08e1888bb117411982271b7511766fe82251ba5116e00283830aee399caf3874e88ab15dc2be8454869f0b9c1a7445585be07f220ec14b02a2344a10bc41d042e3622228c6150d5e3e4a1ebc0050aee0f5a21cc0050aee369c57f8e1881c701a46bf80e31999109e00283830c0615f411f9444883f01a46c680eb1afd0ee61dc982d045236920a4cd4702910f161e28cc31b251076027804919f5106e00283bf0782392220cce631c9a15446cb441584820b8a1ebcd7b15fe367a1e5d38d00690e861d08d9287934d1c3149356878f0da494e43c582aa054c6c043b9b05a37520c4c6130afa15ec0c4895087673924b538cfe8293364c0a48d30874f01340258d328743338c0ce8e0e87373eb4ade8d53032a342a1c4cd5f0faa33340cb8d52870f01dc038847886f30b741b9436580ee01d4c0043618786395a1adc64d278d0d661c28e1f04290d1614d846e86831b34763433b831e3b7a19bd36d1c3e0982148c22f05224d6c188432b8e564a2a194c92109710c961df95f686332c842788b24862f18b4b6542cfab6233346c1819f1a150b1e88282f521cd0a96044808b062d0a7e5938c6084170c941058ef9221507a60f4853a84f71a5428d41ff9b8e4b340ff41e9a90e12bcb9e41d399de0b3a0d7c27b068105ee24395ff12fa139a07bc26d04d203da0a6d00b033244aa081c6d703a5003e0078d7720ca0bd48bf409d9fee3bfc0cc911680df0e6436484ba8007121c23b4001800602741b883672dba040c0008b992aa2042ca9e975909ca01bc929932b026b389c0c5400180060d9c0008371020659d409a836d11fa0a6439e87390bd202740a6950d125d0536b3a853b02f65b7414f8ad9290e0f2c494413580060004081967502da0dc4b6e829906ce1cf439c86790cfa17a404e9551094a042c258975909ca121c25783eb0756521cbb580332a8612fc03f81e88207000c1b881b52d3e04d2007cd7705e60bc4823400380021ce404e800f24a6000a048cca11036418a001c091001e000432d85e9013a1cf415281af05de000c1b481a930120c844b28cad020614fc47d4103a03e067c7954003801e02740008091054a06bc17782c70e0a0c6432d84c110c638443c396dd065608bc4c080e7000606b46f5859f05225d343da4003829a218c117938f26f2196c0db882505e604e43c487810f7a1fa43c9829106b2098c6528385000607242a881030ce210d2177c36306de3842163c1af01220b1c1774321a39e)) (q (ReplayFast.packedGroup 6 0x2b4059d7af00864c12056c0ed015a5464be98cbe815b0f8431285710b8a02b40b996b12f1a303a056c71d1881012624380ad0001000e39b80490c4614ac2a580b3145622dc52886b70c7e4af4443887f109a48dcaae80bb0982121c0a58a0b1a3e292c44786e90f66279c27194f1000603c4b64818112b902ee52886b7257a21fc91b955d1472347c35b92bd10fe48dcbbe8885107a1f0c443884d0c4602ec4fb8a0b0da21adc4478307054605bc4f384c902e102ee002801d055a4fdc1a381350d46186c97c8381075a292a059c0490a9602cc26084870d6e4af4442887f246e054c0e080d70296546405d4153890e03e635b92bd10fe48dc26095190596272407c8a3725e6281a07cc6b7257a221c4018993029629a44478a1081af035c51b40bb81f229a2059c049042e02ec0f682f903da054c1f086b7257a21fc97f8a4517b602cc0b697af13da0dac50b41ed8d6e4af444383e110fe4bfc3b488850dee0834a018a0913ea1adc95e8885107a07b4b59888f0b7628f44f296832a8a1e9a106ca45140611f436a80b3058205b453181b30d621b243f340bb803a14ac05d820c842f28dca018a28841b0be44f041539436500c51340bb800a1adc95e8885107a221c4268623284a0ab4bd693f7068e04d497c89c90d4605b4125861b07020eb451886410419012639b804900020074295854b0032121c35b92bd10fe48dc442800111c2546409a814d02a632640ac80bb2ab9054e03186b7257a221c42388e70396230c3198514829b1adc95e887f246e22145e48c2b017659e2024c73700020074295854b0032121c0248217007f1adc95e887f246e221c42388850c4654640a980632aba02ec5eb8bc503960cfc01f8b1e815b4fdc09a861b2f31012635b92bd110e200c00086cd2722047424384c1003a152c10b899302961adc95e88871006264c444879110fe499c91b92ff110a20f4260854b2a32018c0248abd067e05ccbd482cd10f606940d184850906094c12a80ad10fa07243c988270e82152405d895e82971adc95e8885107a221c42686232f4e239c4ce95352e320134111844f0299012635b92bd110e211c024814b02da05ccbd7875917a104d6bd68347030204d210bd7ad27ee0d1c0c0835d0c3600cc1d58998841b0f8431186f7257a26f4a0e888683fb546450841898d6e4af4442883d0dee18f42e282ed11cd0596369810282b354645f740038d3a1a94001939082a71adc95e8885107a221c42684c10c4626244c3951918ba18f42e297a711ce54d4b8c87510cbd05360aa838a82970f8428b88231112538a0a4d5191579051650585431411048650e8a192fa2286a083ca4f146a5f4452141038c7a5dfa07cd55d01762842071cbcd111e305205dd5332f1e2af2041c0bd2dd2020c05d40db87e25c8206bcd9b2ab903269e4926f06e502eea3680bb017a09f401480c881830534787407988c201e2057d38706f901a67228d9c802b00ac00a406581fa3df2006c0890019018e368810280b7194c1404049a5a64afc96140478e761d7201ec1690a6d005e00b9776806b1cb40da4025aa860a2a00bc5f3196d0056012899a80232e6469e400d81160bf2002c00d006a005c008888d2f9a13041b280571c8e014c00a8055008e001401e83830aee15e46a48dcd1c82399c11383770b3a26dc1d195e70fee56d43a381471bed00d601a801102ce13bc00b81bb001a182c30986ad0c06012473383711bbe016c0318e7b0cfe111c07d836f011a1cd42908eb51bee116c11a84071c4237342878aef05e209a42ad86d10dda4d1c693883080c70ecc02dc035001a0192024c00d002200d435785770af217741ee98312c1e09040328eb50e6a101c1b48e1305c612fc3be4035801a365c01a80170d4e00345b297cd09820d9402b8e4700a6005402a8047001a001401e8d491b9a39047338145044e0ddc2ce8d3b0e8d00d60088017001a001401e83831b2e01a44468163006a399c1e1804907f2108472783d90e3e03e4ab084c1011a35c410f805b1a92012c0a293b3020d016e260800d000a05943f88e4080930044024879b001a01240028011111a058c01a8e670786365c0348017007a377c02d95b51bee0544b018083046a08346e6865b009a3d6202dc00d000a0e0caf3847e80930034008888d001a058c01a8017083200347268e67000a182c30185450cfe01241fe96e919c901262bb8579189e16fc6284035801a365c03485770af24df42ee982f07ba60c46ef865b2c1e34fc10f8df71b9a054401a800d000a0edc1df8e411c9a10cc0b28d0118a6352201ac00d1b9a01346ef8005007a49f200bc0110ace00442bc857b2b6e13ec9ac40118d4e2d94006c60b2ad200441b88049002e016c008800d0d421abcc0d803506da10b41e282e3095a000c3b19337042e391c22e981b07ae01a4002803d0eaa1e5c98981c90a9e0e8201ac01100c6606c024801700b6003401a86af2b5a02bc1e282e301ae0f5c99b845d0e7205242a28ceb033a0ee2057c36d0021018e00880350d42182c031867d0181018e024805b002200d4ad683b30e6a38a414c8f5515de37fa024c3670021005e4df8011806a00141c186030afa00440318049002e1ce40579445011614e4b334017802200340318017023615dc2be80af03fa04ac1d3857d0af600cc30a938c815f) (q (ReplayFast.packedGroup 6 0x4bfc37a958106060564aa38ae9000e056c1b24189959e2b1456d941b110e06245a7844b133906261538ad482df56042788a4d1496171417f41498002052443f92ff06fa0524442883d177605bc4fa89fd031227fa1d1cf0d1dd209a476f437d941628249d28a0684671954a5092f50e6e1cd416583e50466326c5358b75181631f465d83a3000214f4103864527ee16844848cb5232a465ca4f936f0a7508ce32a92f50e6e0f94a5082cb13be0004119865511d60f9c97a80070e6e549c35283e529420b2c39a86cf0d461a549fb83470c12097c12e93fd1a360edc2e8841909761094096844708be5b5420d8057011a0c4ca7481e5083e2d441be8b6a883f22ec320865f0e9e10762c2885c883711140288998883349942078d2c876f0f9c2149265088a01446ba423395a228bc22582330d6a2b7a119cbf3192e0edc5ad414d845e08cc33040a9829a02a220bd2eb28be3c4c69f440d8e7238c2205c73314b6287c1f2840d13921ccc205873914ae296c50692f3112a211cbc195432eae2952206c3e50e66296c20588bf1c7e287a205c3490e6639ba203c6230d6e0cfc38843178d9200cc1c88316880b1a5479644038ee611621ffc00113910ff615e800087af0f6c69f43cbad0e135c07c43c5a20e3b0c1fe91088787154c8f143b98aa2153c8ee43b78c8217144049782876705cc5658bb70d121a4441196950bfa17d43ed43a78dba1e721d1c4f11955035e25f80d68743141c282892886cb16ec2e285b317dd08de11b83648737123c1fb92da847b3cd4aa2823d2ea10e3e001856c87174c7c580437f818e27ba1bec4f10fc508b602a822d001e2462116c1af06de08b21b5c1971e210d961c28cca86bf3c6c6d78a448683152c39b873b1392006429a8340869f0d3c2df85c916dd0d3e2668b68868313ec0e8972a866b29841af40d781ae277a185c5010a0624a217fc6b72a450bf6325844085f30be44f68d8b144d0be66928a0506aa278a176c707097e035a109c9252f9e00ca034c493042601a2167d6a105c50b36aa3929c85835d5c5b942ad8b761714be342a390762aca0ffc6251611000e39d800281e3213407840038ac2000a002c00503fd0a7e0028340808300140204293800a0bfa145c005277d0a0600282ac84ab00144914253800a0ffa114c0050b25089e0028c16842f0014205420d800a3a02033c00500cd07f600288f0822b001408a40a3800a028a0f6c0052ef10716002840c838300141c74177800a5ad20bac0052cd905c6002967c82d70014b2f4153800a17ba0a6c0052c11052e0028434828b001421b4123800a137a090c00528c1044e0028112821f001408740b7800a02da083c0050c3903e600286b281e3188c98e40e3827604b418a816a80f70e0c9a2404986260c5423340038a6a000a01fc63317924bcc59940038e6e00fc001849f009201ec083873d061638c4260854b2a32038c07880c7140d03c6260854b0382031c0a581fc81c722bc50c814b157901ee0248003095e14ac01f80f10e7a038c03d80c7028903c65228a6f146e294451380f10d6e05b40ba817726e2221c39e8a6f0c562344467854b14da5ebc4f68641049e26b42b985750e8a1d043cb8775038a364468484f3024501ee0a9814d00f5038e511863f02410126001849f0a5600fc02480e313be06cc09e80f8820f152c5378a372fc2233c260814b2a3229a2071c9e101c6041c31f840281c72784071873d0299038eb6680e30d6e27244478144829b3c6c0a9814d11224b0a024c003007e012203dc63f020d01260be849f095e14ac39e807b009203e45358a1514021aec183951902e2299cb6889c881f31cf42a581ed098203e451588b7149a052ca8c8a4a81f31cf435b80f91466284c447817113d103e62a580f883db29b453780f914a1012639e817d02da03c40a9863f020e012435b92bd10fe48dcaae817113920d5c0a2417184b24b1c98282cb06ce181c01240499e3601249874153949a29aca018a4081e329145378a3712922942024c0f125ce05340248a4e829b1d24a0d80e282932b3ca1b407b868e01ea078ca4514de28dc9ae8a5080f705f403d88d7015a0d7411f81d2807f1cdc001852b093e05c401f8b0b1582031c557403f8a960064078873d0982152c01f80b30292031c0a98bd2829354640a6403f8e7a2b3c2a5803f157e031c556403f829200fc06386b72576221c40184c11326052ca8c8aaa829300fc35b92bb110e200c2608993029103c639e854b01e105260a5814881e313040788c9d189a268c0a59519193103c65618173159e60e43878ac310fe499c97f82cd15a660e4567870f110e200c2608993125e2c243d180f082e3000400184af02e20d1c0ac817d2a8601ec18980ad03a70e440fc4171868e39440fd4159868e235a0a9c94f17be052c0ac40f182962c12071c2171455035e4e7833d139502b6aa181d280071cf400140498a2e21841f08c4480071cdc001852b009229345198a6b14da18ac35b94032576290443f84872a3248dc7188a1325e60b2c4f440498006152c0008019003a2c1c2958049016602b462f80bb97b2031c60a40b388763272056c6b701664dc443f926725fe02b419f8173059a21ec2f6824f16ed02b661f80e31671000e39b800313be000c295854b0002006400e848700920a7c738854b0032) (ReplayFast.packedGroup 6 0x6c6ca4387803638b206fc01b01bd0df600d8de886ef006c23343658036269a1a8c01b194d070600d81c0830f006c0c3431980361e8a183c01b07ed0bb600d8496858f006ca2842bf803625ea153c01b12e50a3600d887284eb006c4b1426580362582127c01b08e9092e00d89548477006cafe42398036250a119c01b127d08b600d89368413006c4994203803624c20fbc01b1259075600d89288397006c492415b80360fb20a4c01b124100ce00d8032811b006c046410392f246f2060c0c1190e0b1a060c7d9205d01de060827f05e607da03ac979238101ce1dc83c323bd01c6038920f0aa64822038c54f09a1017e00d84af0256381a02bd2071d6e44a202ac7010dce0482029d5810a2e0f8456240518d6e188c95d8885107a221c42688470ae218f42e288e72f4e1b4ca9a971900a2053432f815507be5a1442987a904ca075410440518c7a1714081951f0cbd008687f805f21f1006e0288057087a014c039807100ea01dc010805502920e1c299953902b6006a0a4c73b004101560108053114e00040a4838711ea00840298054829300042a583270ac21b1a011d51b0e1d008601081d12db900860a48053070e008c010866f2a7105260a480530e7d056e453805700a200043b293f680ab14e41c340538e7a23dcb6e83692dba0dbc0ad88a72dba54e402a8053067e05b439a815b11be245447188d50da206141ab942911dd014e029805106e208b20adc739121904ce2a097870715015602a80512ed9044e3108f6681d703aca2f83dd25d608ec37486512e3e121c1f5815d011a5afc24383eb02ba517c37486512e3e0f74975823b011a11b4232898528ba533c49a86c907de0fcc07c8113019600cc15b980281d7517c1ee92eb04761ba4328971f0a06119c6ad40db9aaa06ca066c34f1c2d001e399800680bf154402f40cb8d9a255407c404d86ee100a01ec53b0969001e39b962707ca5284b1387350292001c01e80eb0196013406d80010e52033206dc001144503364ff89c9060e2394532404d809a032e01e8735000e05240658339019a2ab439a9627294203ac55f8133150503361b483392c4e528401e80eb000e50fc367873502922dd461e968d181632ec1278645040e131499f87d702621ec4b4c81b68197001c39a8b072942589c01e80eb18721cd40038149155a2afc5808a8306a2081c432917e809b000439a8007142500f60658735000e50fc35294a12c4e1cdc0a4804d019a30e401e815b157a307c5e68b39040e13c406d919482b72ab456e84f115060d44580918d040e2a0a01ec3d90e3e00f494e40cd81961cd4003943f0d9e5284b13814906722c1c35b8abf10ea2ab45808a8315ba0aa410383510c8a033499f40db8a5a14f4613404d8e6a001c02640cb8e6a001ca1f86a30d2a5284b13873701aa032c1b89745036a37946b0815a8197035469c9751010e08e493a8de506d253a4026c00113b9001ea1f869529421954b1387370e6a0524380804d04c6035406d80eb000e34e4bc580cb2ea22bec0458087041e08e493a966508f237941fc836929d2085c176800114ba3c1c3b58f78800f589ca5080eb01aa001ca1f86a30d2a1cdc39a83712e8a37940add54719c2056cc0740eb81aa4c14bb78b4306e202246f240db8e6a589c32a94a1287e1a5402680d5039603ac00386cf0e6e1bf40c480da8397187c51788bb300a117cc0792652da906260e5884510ba03540c4953504965f1206dc6fd01aa301c63c82a909e2080c06d8233192e5e449c2973e846713c423e86b50902316c658845f0732081631a96d481b7036c911853d192d080e223844b300a316a0c4c5710c7a17140e58843108a214442e83df257103ae02681491582528455e943f0d9e188c35b951d03950136b1394a10e6e01340c48a8529422a04b13863d0c46171435b97a709ee13c427a891b123e239c34792bb040a221cab9884d01d6197a0c4cb2d16520c64bd3404da942062455581492c4e52841198aaf0b8a190431186b711ce4af41d297a7009a09a41018885051a13c427a9459107a252c4e0971884672af45e38599179d0626a50814903122af410388e7158106260b282a906a25284581840713b505be1548351049e1d343e382750dc60c020b2c2a906a2093c320978d0b8a5e0c103816d29a22124098874d2d3206e20add265097505260a4865525ea549c352873707ca271c11994a10d6e056c311816502da0cc4bd6833900021c2c442883d02de2eecbd3416f93fa284415f8a3e82cb195497a89c7046605240ad80070d6e23ac1f395270e6e0f94a5082cb0e6a1b3c351869502de00049fb8347257a182412f825d27fa346c4438889076e211c3a58419084a106c25d8447073a10ccaa38165036e06ec2ad84f115b505be31186b713924af4443887f108e4bfc0b78a092f0628fa0adc65525ea549c352873707ca52841658735138e06240b6815a83135fdc19897ad043a0d8c00089ff139229345098a6514820c1c29e917a82b71cd44ee865525ea1cdc1f294a105961cd44e38001068e346c56e93f71212097c35b84f102b6514c5748aad16022a0c483853d040e1b2ca4f919482b721fc97f958115d1052632a92f52a4e1cdc1f289c70466528416587350d9e2b3c29d814927ee5eb4125890902da062435b84f125760bfc442887f107a))))) (q (q (q (ReplayFast.packedGroup 6 0xaf4181814702721e243e7928b06222ee485280b1046e4282073c36f215502c6112822b214202c484e40ab87ba09044b6403b81560da403080ab05e2554416d82d705be1b3415e828f1d56063413b83792de200ec68c830902c2063c0aa95470982048c9f0913707060d9c02783bb10ce039c3a9875703ce49f43d2854d04de382c0f74309aaa20a2caa3418f831e0bc40308eab0156554416f837900760b6cb78828f04ee0b5c36681611d9e0d9c0a880e703921e5c48086ef1e3a0c6c091928484ef09dc1b196f085e302ac1b180ab06d20d2c0c6836710ce5bc41fe830884ef08ac0588378815721540d58001057a0bc414780ab046f09dc11b42f186de2152147c2f106de000417881ab06760af41b880ab851e02ac19781971c8647aa17ac2f5231d0cee1b482f085eb024483882f523a90bc6000806110aa0cec16d96f1075e0bc40c643af86760184000885505be0de416d96f104560b5c75582bd075e0d2c204828b02c2055418887cb0f3e4d0a204d54700c10ebe09881b286770cec8764379a1ba063c76b434b9d4a063c81b40ab9d4a065c8344061838602ac1b480610812065c74a40ab9f463aec08e80ab033e01841b481c2865f3a947748ebb1e1a0c2477a432d82b65c9217bd66b2af90aae6cc854f1cc908ee6a58df91a0637846298dce820b1c04459408187320204155948681034dbc11d86c90732020435484bb0ff6492a040c6350d920e648a5936f020a022404085e5290e4ff40b542bb820a022431a86c90732452c9b7924b1b8e05ac2f24105873218d49b786c922960414149c3db08ca0232082c3990c6a5ce4b4f81050a724c0c9b783e705260f442ec82ba85270e6436486352e720aac102423b8c6a1b241cc914b24960a4cb4b9487055e269411d983705be0de2149c6350d920e648a5936f0526041429c863507324c0c9b7924b2e720abc3d7969f07ce545415dc2bb087d0abe040812d055e49e2082c6350d920e648a5936f262e0414149c3db0bc90a2e26e812084b3554425982d70246551a0e9c03103a508560558f1884231b34bb581f306c904ce2ef84b6815b191c4e4407d9a3602b2029c5630005011eaa884dd2531009624682b901f1005e029801708760d24a8187390e76199436883e5008e01f445d83e5004a2b1451c8c6500020ac4089c5c9083a53ca012c541026613c444a97c9109a009203ecb0118d2323c35c85bf0841011e39d805307ca0d2468d80ad0916005ca8187390cca1ccc29f804716024c7c44886eb25ce054c0008a41274a28ca023c053002e10ec39986eb0e9e0d2468d80ad0916054c33286c50dfe011c29f81132f9220e414984ef070626e2029c7390876005c1a4873b0cca121c3688d1b015a014c03e80470a7e084441c838311c1084635c8b010b7e4c7c44a8893108e20f49e586f1073a13bc1088a8327861a9427142119ba22ab2023c3490e76011c39c873b194619941088af11ba22a9a108c73b14f901f6571807d16022fc42df8dd116b25b040008a4c80fb346c05686d111762b9c35c88e1070620dc45a854d1071014e21d874e808f5b04000840a804b31246418c8d0b8a53ca00bc43b0e72005c02980250dfe1b1400b84870dd203e415c82b7069210ec39c80ad075e138c27e84ff28ba07dc10a85b6804b0d2421d8017008e1bfc36284870dd203e415b802526125d5a012c2b9065a0092029c08b010e105a023c6ff0d8a121c37480f905720adc3d983492a061ce430086090e2e3614023808705160b9402e82112a7d011e37485e7285e16c410a895d1b864c2200bc2f7002e0d2491a86090cca1b4421d95030e721cec399800111a60cbc2058305008e05b415080530e464b0c2f88a5f148201f4519405391224b9c02940178692550c68d80ad002e4c2419886a50869005e1a48d1b0e2e009439982f700020d7c39d842704b205b421d83492a061ce439d866507ca0004023801700a50bde36397ad08760d24aa1834b02164fdc30d825f05ed0d2e1588349253a5e741a542f7806612bc1d683a4802f14fc40f8823101a225c5db87232586191c5b48b2b169e1ae4278847d002e0bdc269443b8692540c39c8665049a509422784510a7e10ec14086cf08aa05b40298823112e34dc3914455869250ac126445188761cec1f2443b849a0d2468d843a889f0934a128665089e29ec1ab8aa4889f0d24a8187390e761c84228824d15c62b1c574955d089e22546b7884d0f6653cc2e28ae688a30d24a8187390e762b8c3a78ac72f562ba2227c3492a061ce41268ac715d2498c312844b09e215bc56a85c50f662b9a21dc1350722238221cc5bf0b8a30da21bc0eb2a3110d632897be885b1a24289407380e6442c884854d221d109e0008304884315049389477263d03ae1d880ea819715842b2855f071d006e00d80ca8743006c1d0441f803638fa18bc01b062d0e3e00d838e8737006c1cd42138036084a024c01b00910c2e00d830a8007006c00140ad803602b220dc01b0a4504d600d8134868b006c1a2432980360ca2062c01b0189106600d8582880f006c40e4403803626d2140c01b05010fde00d8f9887e7006c52343ef80363a5a1f6c01b0bb50fae00d892687c3006c3ca43df8036212a035c01b00d50f0e00d846e83fb006c0fe43b9803638e21dbc01b0a8d0e9600d89988717) (ReplayFast.packedGroup 6 0x5c6c7188739270e2894a0d8a3680c70dbc0e889d706d206ac0d3813106e209f44e4826f000e0bd418292eb01e60c245138a5114d2285c37e80630ae2191410382a9213e45d40b794d10a1a1bb434943098a7e355a17ac1a724990bc632c80a885b742ec786819723d50b3e15f8afb04510a7e2a084f124c509ce22385c30aa215347dc41878cce19b408340ef83ea03bc046411f8e6a047c15894250cd219dc0c3836f254e0b8c12f829f05020e1437583ad0b69061ea9d8735002a1cf408f806b0ce219dc39c82b1062a0c4c1e192a72856550c29d818703a60f84174424f83a600ca11fc3150626023208fc11f254d034e08580d3047e4a7208fc07d2856005412781a7023d09761398f6904d23dba127c25f04ba080c30d807d16da0b3c0ea84a7049d074e0e99444859f0c5409688d6849f11b404642478c36097c12e83a481f7091c20a401585621b3438292a700fa186c07d81630952005421980410ad2379207dc3d905621b3494e82e902d208fc046824f130a03ec284898d0411090e1218c348593058c0354139806604fc09181388587000405642af9d463a842a68ea6853b03540b8c0d104c1028e12d80a302e20a0a146d15d22ae0b248e7422181961cfa086c10d066108463188424802300041b8829d04220d9c39e873504420abc035848700220db414d86cd025a0a349f081d52dd21fbc1cb885509c60d74b5094e8855f494c03542218e6a088439c82eb003108861b8821106ce004433e86730cd60db414d829d012611cc110816310aa07544be817501de5a6c0b1928d06ba30a416742118536084439c82af06ce0db439e86790a764dbc54a8000855f0b0c108837105b65434000870302fe0aba175c4ff09fa0752157c36706da0aba16dc36703f50b0eb4f967505770dc40da4211800208441b897ad0576152c001830b064d0aee39c82bb0cfa084411084af05861dec1f8853a858718c4b9c42bb8e7208441b886170ef612bc09683452dfe0baa108c3712cea129400182110dfe1c0c29d8001095e04b41a282ea855f0a641b8862f0cd60aba108c10b05320d9c1b6866b0cf219cc0ba8001055e0ac495382e304223d4a157c17503c2010c083429f83b24db401983b902165eb210bc2ed01b501c603891272dea44aa0fbc1f706e5055647a873e8027085c009414d83220aec16189dd029a14fc2a189d713a65bac9819447053e27220a6c2c313ba05e40a689df16f605549b785bb24960e6431f86d12efa1adc44a8893109a20f432f86f112ee111c277848d2756108c25b815b055e07cc097429f939a276c52e8dd082ab1d3c0a689df0d7a0b0c4ee8d690bc105360bc829f0e9e053436082da829b05e416189dd053e0bc445d874f0d8a18fc45088a507f25df441c85c92f92523c44a838302aa0f0442693e10cbe19840a68bbb2fcd0bc6229874e853f05e414f86bb05b723d4056429f85862774bbe8893107a1b449b785bb02f225dc378848717760a7a161c1792d8d0aee4ea81792a1d085e10b842882f305e40c8c00713c105e64e6853513ae05e4297877d13aa14fc35b819113ba18c42e589c91a4a4bcc1d388951c1a211c9b793d10b762aa20bcc53913bd03c6243843681d70ec407584e4815b03c415d89f1015a005c50040ad8d6e0aec4f880ad13fe03c44fb800714065d8495e89f510fe48dc0bc92d113de349418c82ca82f3001c0bc8a028577001c1bf8a02815b02b437f8705140227c415d89f3051e03c44fb800714062ffc39342bb815a118c39e809313ad02b6056828f8e7a275a056c0f113ee001c501853f051e1ce45008cc7280627d4056800714064c7c18c89fc851f0b0c4488749000e280c07889f70a7e500496989fb13e64f4415d40f181e227fc93689d705b61adc0038a030da222a445582f113ea13c42a088310aaa155c17a94650e46191c14789c885eb1adc4498891107a1d24a0d8cc485e30fc40038a0309d63812078d26d13ae0b6c35b800714061b4417885cd13fa178495e97a70b8a221c2a680f085e349b44eb82db0d6e001c50185c713e90b6e3438a0085871ce4500429f8e76275a147c0d513de0d4c74789f084ef289c50b83fb14d109be8c891af04d63dfa11bc495070108ae1e48eb2844f039c4e6422592ca2782110c673044d013e02789dc843f00dc3e440ef8d9203ba054c1750151070629f83b281c713fc071418f8b565a220c6c3e929d500963828024810b1aac14f400d810a0032029c55d00a504de19f813682c3056c0e04151955e2a2419e8a9e8273080c1c040ef872e0fb4bb540e7953e0cfc557403d89fa121cb9883d308be00f2072ca75067e03b2067c8b1030a005a058c6cd1b9613f41c9897f2549024604882f480cf1a7411040618586256a027cabf067e2c1a01dc6d106aa1a14ba44037ad3e00ec058909700c2000442a82db2156054416f909d04563aec07082bd006e0c443e687970392432c84b8d730a9e06cc86381092d0e019a01bc0b110aa000401d909700c20b6c85582df213a08ac16b8ebb01c21b3401b90bb02a235cc17990252a8e048c18490cb0982430c863804f0a9e033a058c03b035642ec81280b105e6039a058c00100c2057c077803b219606ac073902500960af475d8037028e02c426784c92186431c219897d0952431410f90c101ca0c92058d0252176)) (q (ReplayFast.packedGroup 6 0x1863998ad30c6e14e424d800113c1016e29f8558802b001c0e8836900b60054ba58dee802b0dc40e8800d06d20054003805b01d6540c00089c905861cfc56c8e1d1c360e742dd807d05f2289403086d10c8e4b3c9708891063e2af2030d36504ed016e00680eb000e0054000836f06d207440308f3f2a1a550c02d853b043a02444e64061801a03ac161836f06d207441b881cf258e0b3c69c976f01aa022c255823d0372599cb49865b0e72018429d80d70641016ea888016802b001c00a403da952005a00ac01506d23e7c00b8369002a3e7c07880150e72016c0e88b0101063a1c01e83710166028c93a81f516125d440558bcd14ea10e46e840ab8bda0702051c0150e720da41b780830146022c01e86cd06e20b84a7480ab04920874057849b2aaa02c60d48036815f121c00683e2815717745cb84af2abd016e1b480152a06121c39c836f001a07440e681cf03763e7c02d82e1253a02c4352966709ce04c42778ac901563324683844b054502ae5588aa50c7e495a02dc369002a540c7cf805b15a6005439c800d03fe2bb45588ac30dae1bec0758b0502ca2a1c031c6590311016e0e8805b06e200341b4836f002a1ce401e80631f3e021407580ab09362bec61c8091154902ae36886251f3e121c25284af09ce139435282710226162a042c53f15e9018ea8182a2807b0da400a836f039a334c0678f3e802b0da403180850352074439f836f001a0dc40e681cf016e53a407780f50d4a4a7408586e906ba1b34325803d03d2072c05784050882005405540b7890e02140d4806303a21cfc1b78369001a0dc40e681cf02a605ec07593870a7602ac08b80d28157192c1ae818b0396370c0528441187208ec106408586de0da400681b9010a4a7435282b3056a02aa042c00d03720dbc1b481cd039e02140bd812b014602ae06880c481470acc59b4085801a497c0e781cd06e200340e8873f0d3e0da41b794e9010a06e4a158063014607640b840a3a9d21a8c34f873f0d9a083405184e502d614ec4bf84b481471364bec40858372181c30d8145029613940558e3480c7493c0318083880600340944063801a123c0c1870300c613b41d5801a80c70da41b7817f03061a94a74929d03e200cc17684af11c1016e55380c7157101361798147065500361b4805b03560dc4006827d009a069c031800701e60be2031c007034e06ac1b8800d009a0004bd6858e80b7073409f805b000206ac1b8800d04fa01341b48d1b000e0be202dc1cd06d20dbc042400d86d2069c006838500b6018ca509417043a30e4bfb82c32aa21ccc06b8cf880c7003402681a7039a018c10e892f0666346c308825f12d204fa031d7f7125d016e00681ab039a073c003805b2f0a16b41eb843c80b7003402681ab034e07440e681cf00b6018c48e405ba49a016c21380f3125d016e042945f187100360d58371039a073c006808d123a083c02d813d0cb2037c14184db09c2096c116405b834e4c2402681cd010a001c02d400d83560dc40d39309009a07440e6808b0cae0dbc006805b80023c7c4f0400d8116195c04280830e7e1bfc71795550ca6016c37483a90146003410184e28107022c2eb835a809b0dbc0264063a82e59fc27e84872f490136031800106d2073404281ab06e2020c1b481a700c6074405b8007009a427c85490a3017a3d1a026c0012f5a0e6c07284c104fa065408d826f034205540b780dd009a30aa06ec195057a14349758abd0dc2081c8ba916b1ec237047e4822f01ba116424382530eda1dc4090914d0f421f7c15081ef118e0d0a026c64725e61b7444a884725d62af41038dd10b463f241ce83bd095e01320b7cbc9179614fc5e8415580025eb413e811b02e60cfc55280c7193e1ce4059816525d6326208dca7502e62c8c0638b5c81cb3dc48e5919f22fe02f61178a58816f06ac1b8808304fa0da40d3806300025eb40e886e729d21ba405b802903e658b405e81550446046c07287390bba0d3c85f836b23dd039639f80e50cb642b492e8f70816f0da4031800109c213740d386cd035602dc16d93e11e1210f205bc36900c60004352929d09c204f40d381ab095e02dc3b2938d07ed05568cf90a3032e3b8a08dc0bd1ace09ac32781971ee102f684f917f032e3b7205bc4e10dce06ac0e28e7706d2074408d873e809b427c8b58f612312461c06e804c8107018c0008369017a020c3bf94e8810702f41b480630002069c0e881cf090e04c417186ab056605bc26d8083094a0b82041c00105b6020c61c953f29425fa4300849b0e7d020ea1d8083016e05520b7c0bd06d2018c000848702620b8c15986ab06e206aca8c821d2aaa0bc41164131846a0e1493a8403001a5e9205ec06300020da40e68084812b0a4c9d5406386d206ac0d3837106de018c04a80bd2a8e106c17a40bda5b6123c17a861b0c1e0c1c141838529d1025604a836f06d207440e680bd23ae47b409882c3010b02141664131857a0b14aa8900a817b001c182409580c608041b481ab034e074409881cf039a0dc40d381ab06d2018c0b78f7f217a02541b791d7235e0aa478780bd02f2484a17ac2c32aa2551403042a9a3da3db44078f3f04c6402ca508c392aa105bebd688b110f21e1465941318262001c07989d70612289c50b86d705520c0424387c50f8210dc423874914d2) (q (ReplayFast.packedGroup 6 0x312032c07d1a36550c032405b80b601aa032c2cb0cb203540e583ad088900461b3806700220dc403281d5027606ca032c06706e206cc057801100f60dc439e813d054a54ec032954301a101961b8807b054a54ec008873505d60a640328ac8815f0aec033c01105d601ec1b880671216074c0ea40678e6a0a641b881ad09ca10cc1d5807d0356019603f8071023607040b28146802300441b881970e6a019403380af0e7a01aa057c01106e2000c057406780ca035c03d8011032e550cb4580ad0742019c06280af830a016a033c29b2c69019606b8011032e0cc403392b702f20192033c011032e0cc4352869d0e0a0dc405781b280cb00440cb954306620ae4199825f00f60c5c06b8371256e019c001805b00ba0194b4d40d78022065c06b810b0219035e008807b032e1cf439a812f01ae543402d407b80220a6c1b686790ce6065c38295432f5a235c158807b0216093c17141679c1a4aea068c64b01a2084a058c0b1032e15ac8908369079e0f5403e8d1b2a8600ac1fb40b1816215ac1b7816700021b340f79121024a226c1ca8369152907be0e78001016215ac1b79121024a0f540f7849901be51ec0d482a683df0b941e341e9848e4a9a0edd06b23a20bcc8f641138226274a0e9c4692e61071600c81968383046c0638146835f262c02e929283570044147411393ba02dc31f97d124da275205ec0bd2919040e08184430225067e230838e832f001c79f4195828a14920c4c65b002d05ee8cf82152cea3bea0bad2e70e9229fa0b8d38b279905be2a587be82cb0d5c53a415d8c4a172417f40b18ad6001c2b480b1093a0dc40af8509094a226c031835f13ae13bc0dd89b10a420c142ab882f246e2784391863b0c8e39ec57d89c88163127405884a524a102c625280b10ad20da40ae854b001a06e4000812b02be12741ae816506de054c9fb813529d21824092889b03a50596000836902ba003404981b906ba04ac340818b014a10f4b3d823326b105762b5804482ab14ac29a854b0032074406e41518d1a086473a4017802e08820a6c017307504ce00b81328297005c1134147802e05420a2c0170ef504fe00b82248263005c0f440ed802e03b200cc017003104a600b822a809f005c0274121802e28ba08dc01726c9045e00b8b5a822b005c5a84113802e293a087c01713bd042600b8a428207005c51a40f5802e29aa079c01714dd03c600b8b7881d7005c58540e7802e2b02072c017160d037e00b853a81930f6c06440dd802e14ec27d800281af057c16440d3802e3cea062c28d14a501ee335867302e901a627d838f0006111c03d93e080a3014400b80d701a60392028c01701a62a9c02884611542111c06e8aad155e267455583190189014602880dd018a2ab2028c017155e037455686f711b2237406f8aa30cb201a402840df802e2abc06e8aad01be22443a494d528d62a24a12822681bf035c55880dd155a5dec06f40e58032273206fd717154901a621b92eb076201a206ec0d30e7a2a9a06bc0d30e6e2a9a069c007002e037454f80d31546035c552870315620fc492785cd02da2aac4e682270db2000419186cd14e60afc3e980150566048cba240dd81a62a8c06b95111549035e558853f01a62a8c00b8487155e10dc555931f11224b4c3a48aa1280202043a740d3802e2ac455780d328062a92069c4c1139a005c55780d30912001c00b8aa328d621fc91b8703156200642a084cb263e26543238aab155a29cc04197170cea0fca069c0170672101c07340c5802e2abc35b862327da001c55880cf0a9629ccbba80c5153d033e00b80071e75031600b8aa70e6e2abc37b88d911ba03141a392a7139a550c30880192eae01460288aaa818b00044e640178e76005a01fcbe90a7a2fd2010c021007e153c08140bd90162034973889310ae17d426540b7829a2742059c10f2c2603e2057c15d022902aeb7583408153032c92940a38306006a045c1af03b5008e3118022810b09741374075800e018e00b873e80c304241e5954680b7005c0bc853a807f01d487f403d833e3b3200bc03d0002005a01ec03d00c20d34a81803f018e016c550806300c2031c39c8aac80c7018400b80850d0e031c552405b807e28b4030403f869a540c03087390d0e00fc6098c2f1dce2f2c312848700c21b4437c8437157a17146e88062807f1ce455f8739069a540c00b808b007e0d34a81801700c2016c2c4403f80c21b4439086f901663044225862501462254968803f063219640c48abc81471894030884d055a4c72045c34d2a06018439c8721014602a404580b281531ce455f8061069a540c39c80a32f0e016e02d8ab281470184aac8c1b0436307a045c29f1821020e32883f104525e4405483ad0831018e0318a74802f005cbf88082802f005c4e840838efa018200bc017010600f412640838d0e1ce439d89d7002e018404180c71416005c39d89d700c21c8445c8e308107018451188b91439005e045801700c21c84206401780c21cec4eb86d10e4218fc22580830b925eac70594f30706217442c883d246e545c66384ef18de005c68f408380c2020c045c3490a4e005a041ca21018e283a030c73313c21cec3998af70e721994399806101061a1c5588aed0d6a2b842438ac302e610dc58285c50f1e5e3442e8a87108a2302041c7331611) (ReplayFast.packedGroup 6 0x1b4409f89d70a7e009405694252f5a27240b686470e1100960b581910da204fc4eb853f286a05b401283392612014405b8d250e4d00960b581910da21afc09f89d70ec214fca1a8511008e0044012815f8c8e057a0b5c1972a2227520afd2c7139104fe0358047800e27840cb813f068e01f49538047284a2724a54810f0312034c0e88373094e0c541bb815f098e4bca0afc63f02be282c50497d1140e0e34625415f832e034c09f801509f60e3c1a3804700920dca09fc13f015a043c6a2887f246e057c4e4819125e601420afc0672fea05ca09fc00702be04fc0b5810e82e7011c963415f8672019c00380ad021e04fca6a887f246e557420f815f139105ae19c8067000e06244e9940307d6275209bc13727d1059e1208dac811b0924046416587e2041a0b0c0c10aa233220afc13f06ae01420aed3fd04a9056e065803681d7042c70840e781ce03aa07cc0df0a3a1c0c07c41538196070a07ed0272086153c82040e780a2031c073406981fa0232001c0690005051e58880028193196c0644027804e000a0a0c187000504f6108800282770d6c001413785ee000a09ac88100050046008800282635f64001412f85fa000a095c1310005047e0df8002823705040014117ae96000a08ac9d90005044e4d88002821b3224001410987c2000a082c1eb0005040e997800281f7083400140f58826000a079ceeb000503c61e18002800b001400140ef9cba000a072ce890005038e70e800281c32b6400140dd99be000a06bc65b24850346b288002819b5dac00140c5af46000a05ed369000502eeb478002816705ac00140afa70e000a055c6770005026e3388002812b19a400140898cce000a041c64d00050206325800280f7192400140798c62000a03ac735000501ae39e800280c719fc001405f80c6017c39a8a8680c7272403186b70da200049fb805f0022009c64485bb00d20c0c37988710e92059c9b885d5010229da034c34705624fdc0088027191203ecaa1815906e60b8c0af81cf01de07e2031c3ff00c6045402f873529524fdc01380f1022e272430d8019017a0e74bec406387fe017c1a393f72f5a009caa18d1b0c220294109405f87fe272402f8015068e550cbd693f7014a01d403e84910d9a0ac410486111a365ff44b3800701c613ec0aa838f18d64a640358f5101920d94066405f9392001c00c854b00e901561f88194809f1004133403b8e06020a015d4a90269009e1a3811e802f122c0c6401387ea08da002c6ab03f9000e02880130002013c03a854b003213ec36680030e0a0ac40aa94110256121c25a80e50d6e54b401380170a160744bd69425068e0e3c09a96e1000a03241c892bb1c2e21fcbed834e804f013c5844013809e29b401380750006039469289c90d6e1b9401588910a6a01e41c6874900fa0ce4009402b81ca223c51940278006013c96383670055000e55f807500aa1304027854b002e039427d81d10006009c35b8e31000205cc19f946b0d9a221c442887f11125044401883d25fe1e4408e8069026e06940d180e110fa07243c988270a9200ec05580ba80ab013c03a854b0389013e39b8074804f1b4436b8c0c804b14fca10817510fe224497f842d0e45001607280051c19005e03a926d0e6e152c00b80191499005e57480a900e9004e072870b14760016567930307ce004c925936f0482020432881050009004e0408651002e14d4009872f00c5005e92581f326de0e6431a8017089212dc354848d0292056c214809b25221fea00bd24b03e64dbc120812b025a056c04a4013873218d434f80250c22186c00980250d461a9400b839926de013c013924b0a6a07cc1cc936f0c6a1b24031927f040a1ebc1ed93fd00bd009e36785bb01ca09ec277846a804b1a8c352924b03e60e649b7802502b604ac00e824507ba14d43ff8062804b1a7c31a810726de169404040178e0a4dbc31a8055002e16a41f385a702a608e40834017802e4dbc1cc86c9068e01ec0178027004a04ac00e83b9048a14d444c407b8c6a492c1cc81f300aa1c14123823280ab0ac492581f326de09041cc85e50ff60f6c1e8801d065a091c1c380992fc9005e00b80550f66020202ac017090e492c9b7824107321b2402a84bb00f61ba42f28089134901ee1cc84870d92015425d95510e0a4dbc9e0802501f2064c04482b7040a169c0b040558e0a121c925936f0d921fec374802501f20adc3288160802f4eb4031936f24961b241cc8055002e52843fd4017890e4f8425d80170e021b9c05940678002065a02ac067275a492c9b7824107321b242f28dcb05b201540314067a75a528403140658b8609cc80a854f1f6d016e49797ba808f001c015c1970022018ca86802b06e201f446d80dd0916550c1b684fb11c20dec1c892a509c61394b5082e3008d00ae03e802b2746004402d806502f20e34211856700c5019602d807d091600aca868d1b2a86004403289c9052e0a5498493c30d3a30a403180170716141c48840658022018c00882631b6601f4a86805b00ca13bc065835f00f629b45228a51146e11f40ae86b7137a019c531407b8022044a033cb3f02da22c2032c011021203d408180f280b701f4245950d1a36550c1b6801106e2016c06580651b6601ac1c896a100cd01ae20284b702a604ba033c06729d20a02033c0ad025e)))) (q (q (ReplayFast.packedGroup 6 0x804b7c870300d6015403a83030d9a147c25284af01f603d403f807100a21d3c0a6892f27aa031cb828abc805f003c011801100ea019c035805506e6129c00680a5005e00c415996f904ae07740ec83b707de1294497810900e100be00680a5004600440078075002a019c0358373062a129c3668033005e1a04b5d8045036e379402788fd08e2017c1c184a1029e0e4413a92a502761f44174812901ee07942c38b1a80bf003436680130265013e00680a50c36186416984af0271011600680a501aa0982019c00d04ca00cc06f80ea802b008c00780670022003403c8373094e0c5403580f100aa024c9c2835d0d02005430880a503da00d4085969f038e52ac679808b094200f62a6855100fe00f403240158046003c033801100d601542538373062a03c404980b2801f07440118015008a01d40dd800f0296053406386dd01ce1adc55a8f830a824fe2007c02300ea003ca3580e6801f06ec006816d004601d40e8801500ce22243c881a3023a0dbc1b482e1034e014400781db046a013c28c4059925e00340b6941900a1013e201802306d20dbc00a80b1001a06a40c1817f039a004438180672c1a013c1e98095079a52546d1851f03c203ea027c00d0046013a01cc00102b2008c03a804d00aa0044006868104960b9c1c2810526f23294466803900ad00fe006809f066e013402a81ad2d3e1b340118095013610bc2198107000a038434f86a90e060b9c07c84ed070a4de471180910c8600fa029c02309ca03143754037804612940b1871f1136044c9ba400d806e0da40064037adfe00dc0e1805f00a60164006802300be02ac05d405f801a008c01b81c3016e1a3402f805502a2007c082405f806e054a006c06d0002008c01b805f01020134006836f03724a7403e80bf0d5601a410f4081806e0004036805f004651cc1b7929d0d5602ca036c06d006e000400697ad06de0da40dc929d05660a72036c02300d6017c1b1802300025eb430d80372dfe070c0a281b50142045c19b405f806e5bfc0fd4037806e032c02f40698166037a02fc0370046017c926812a80bf017c0e7800d0955017e00097ad006e01540d99547249e037c011812b010223ac0ae4049815e037a01bc037009206d2026c02300d5012600a80372a8e06e2011c0cf03a2008c0da802302b6033a011c0cf0e6e152c00c8023019e013427d806d034e0e3c22380cb2aa21b349f081ad02ae02a402487050d561a04b7c80692afa017c02e837680bf18643028705019e1b34026873706720b7c1b38595050604842dd80e7011e017a034c19f019d017612184a68093008c067804d09f601b40d3838f0196554436693e10152042c0248c6b082200ac0f64049819e013427d806d034e0e3c06595510d9a4f84054804900ba55f49528681021e4fda024c0cf009a01b4aa881a709f60e3c06586cd27c2008c054810b072200ac0c58099009201a204cc04d04b25b5a034c0cf009a13ec03681a7071e3c5c06595510d9a4f841e981570e6e0dcc0fb828900b624bc0bd4023819e013427d806d034e0e3c06595510d9a4f841e981570152180430686110c7602649fb86812afa0274034802308624a94a96406985be07d403483728047033c22387370b2a16ec06483390046039a04ec6cd05ba0c4cc0680d6813301b406784fb034e067a047c85b0e92539a036c0cf09f6033c0e8806d071d013606781d1019e032c02696ff0385013606780cb02de023c0d684c100020af4b4f88251c224e3c177836710c601343c3408f819e49b4047815f015a026404e40adadfe023e06780cb1c2202dc067926d0196070cb7c86811bd638441b3938f06c61e1c06c826d006a218c047822f0202030a051c04d1049027634096f90069022e128809c80bf197c98e86410c7a0b0202cd24d01bd015656496270089007e045852f00aa028c29780070a3e129425184a100be0a1405c80d31ac20494142950d03061c0c223847b00b203a400f405982d225f4098401f80ce009419b84470022050c3b382bd028203341ac830f00b209fc2a8801f078a350422b401f857a0ed400f83bf279a40c47d982fb220d017ea8680670a5e128425180250306129428f80a3000e1c0c22383df0312004405683632d86004cb8b82bd066e050406680b5027e01649648e6c80b303a422381430ece017c2a88e9b036201dc02c83bf2aad017e22381af01823504afb401389ba136c009805e827f09fc2a8892f220902b6a8680670306001c22380ad11c20ee2056c01100ce13f4012823f2d865c5449788fc81474934003851f07ca13ac564408b802a02c203ec0250836000202fc7030a3a028a027c1a90229011e05b804f2f5a011a027c04f2a86055409f80ad00be01f40c280250002057c15893f72ffa0044013969f18aa037c48b826923060e8c0ce90ec809f05540c0815f036e009400093f70c360ac4aa180ad2ffa1b3468d805f02aa1c140088373066a022c18a819b0272013c25781a082bf04fc067415586de04fc00380250002034c001413f816e152c003870500fa0094000801905625eb49fb810f00021b342a5801909f6055499584e4821f009400086cd035a048c3b240b7868e011a056d425008f0004012c10f004a274c0cb80470022064409f89d7015a057c26540ad8d6e22443a49371016d00960cb816b0322) (q (ReplayFast.packedGroup 5 0x44007804d005a00140068681001206b400a809f03160084085811904965be436684730126037c0bb836300f201bc37582e700f607e41208062804300340858119013e092c01184e52f4210cc23980df003a038c66e885e8013003400296f90d02003c0118035014e04bc006800f000a5be43408035014a029c026802d004603ec00482ab1cb100260118048800b003c00287030046002401081b7050e00a604a809b02c900860338015004200a401882d1005d00c600a89af00cd00a600681ad0046004401495550206060c01d8ed8805f008c00480ab004200340d68011005203bc132808300ce0014352802f2c3a021c0ef83ad0b6100be0118011001a06b401480ef057d00a600680290a3e00840048067000a060c0bf8703004600bc19b80fa805f5e2413a941680530084006800f035a0024b70802d004600449c78deb05da3cbc13680ef005d008600681ad0012019c002817f0e06005401180110d9a0b5c16f9547270a09d409180950156008408f804307ea04da010c0ef1b4612bc17640098046003400481ad0229002601680230022003c0338021002a0d8c039822f00e20af40db969f0012019417d82af033240cc81a854d207100260118011001e0054b4f8143001a019c01684730a3e1c0c002828702820d8c105807300420af416f892f04c60a4417984af01fa00240f34005801e00b401480d5000a24bc0384005802a00b4014800d035a035403383630046060c38186cd013602ac219800500a605dc0488050805b013402a402980ce008c008800f04fa00b41598029036e00bc04280230022005400696e100ce02ac1b1827d03061c0c19c86cd02da068428f80fb066e4db408e9547095e048c57c80e728d622243c881a3037a153c49792111ef646348d58df3012d00be00a833914ea03b4a35887f24ce0162016c02305da0034014851f03061c0c13080fa8053008c08a4015801a0054b6180150046003c03380110d9a00341b9806b00ea01540178029005a042c1698031042e06b4081805b1daa38540304031804600440078373001a019c00a806b00aa00bc01682d3021600a403a86cd01be147428f84a5095e03e4381818301f60df4038892f026a16bcaa4402d804600347088cf301be147c38180fb0116007c01e402980460044017800f00ce01d40188029005a00cc47e81d7026a24ba019c00d2df21c0c03382b3005200c4017800f00460044035805506e60c5425380150d9a210424481e3003600cc29086070c1e00dc07984a901a202ac239403780461224290800d292a00dc4c6818f0712044a019c02f00ce0acc0118011001e0dcc006884103c6) (ReplayFast.packedGroup 4 0x86011804d000a0024008801d02264dd400f800d0036060c0bf80210262136c1ba8cc900a1008601180050012019c008801d02261c0c36682b3008204c200ec023003600240028067001e00b400883dd003a0bb402b892f0566008c0448257026a03bca6681672d3e077c0968126803b00141ee802300360034007800903061c0c033804d0a3e12940a083372e8a004e18e84a10025006e1b18014801300541b180150036019c007802d0012024c00696f90d020014011801109fa13fc00e82b509aa0b5412580db014e029404f94c70282040c07f80e5043a023200ec01b000a13fc27e8067001e0134260802d0012024c01180110d9a003414581b72eb2036cb4f801d0216037c25082e70856046c0e380dd024e00e40b08076803700541b18005001a3584033800f005a002404996f90d0201340118011024a5d6406d824b2c1a006c08582e70dd602f40fc4009801a001402680232dc2041400a800d2dc2008c008800906c6008408881ad0316029c05280fb1bf2340c7118ce7061a3782010c00f098206dc00ec00f0046004403382bd001a027c0c5810b271e1e1c0518862801300141ec800d00ce003c0268d610a121c7c18a9745007e06da002c067009a1b3400680052df2002404f818b0216008419480df081e0072010c0670046))) (q (ReplayFast.packedGroup 3 0xac436687050082563c1c881e88013000c026801902e201c2001c003000a00041b781588007001400680232d260dbc0014005804601d400a80670046013400280090e06002c00782ed05660d8c00982e703b200a2009d2530e3d003e002800b07b200240268067001a004c007800d000a1294004851f001600540c1870300ce008c00880fb036e006c1b18336803709e4ba8400b801a003c004800500ce01340118011057a006c00e811326ea129400f80211ac203a400584a1028611343418767005a00bc0cc910925460e7a017cef119263a82016d01b1fd23e2c807823100960d82010c0230022007401080d5028d) (q (ReplayFast.packedGroup 2 0x1b340018705001a008c0088007008e0d1c013804d080e06040be802b2a860dcc9fb805d0292186c08680090016003c091932b06f606dc06f969f0279003e002800300460d1c006800702fa00ac158805d004e00449fb810d008e0dcc0c095430292186c004800b062a13940f48017035a36841a8400b858e) (ReplayFast.packedGroup 0 0x9400080050562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34324 : (runProg 6 (evenMask 217) (s34324,get4 s34324 0) p34324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h22 h46 h60 h64 h78 h79 h86 h91 h95 h96 h103 h106 h111 h124 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7137 u95 95),(R u1 Z4 1)⟩,⟨Z917,(R Z4797 u78 78),(R Z7770 u95 95),Z917⟩,⟨(R Z1946 u46 46),(R Z5494 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2737 117),(R Z6536 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3874,Z7281,(R u68 Z168 68)⟩,⟨Z1178,(R (R Z5068 u22 22) u86 86),Z1178,Z1178⟩,⟨(R u57 Z2099 57),Z5816,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2914 57),Z6733,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R (R Z4170 u22 22) u86 86),Z7432,Z387⟩,⟨Z1367,(R (R Z5183 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2273,(R Z6086 u46 46),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6843,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4499,Z7591,(R u79 Z639 79)⟩,⟨Z1706,(R Z5320 u91 91),Z1706,Z1706⟩,⟨Z2576,Z6306,Z2576,Z2576⟩,⟨Z3422,Z7025,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7168 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4820 u78 78),(R Z7833 u46 46),(R u4 Z973 4)⟩,⟨Z1971,Z5558,Z1971,Z1971⟩,⟨(R u53 Z2754 53),(R (R Z6586 u46 46) u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z3977 u22 22) u78 78) u86 86),(R Z7328 u46 46),(R u65 Z213 65)⟩,⟨Z1235,(R (R (R Z5090 u22 22) u86 86) u91 91),Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z5838,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),Z6758,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z461,Z4222,(R Z7453 u95 95),Z461⟩,⟨Z1470,(R Z5213 u91 91),Z1470,Z1470⟩,⟨(R Z2342 u111 111),Z6148,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3211,(R Z6870 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z674 u46 46),Z4643,Z7646,(R Z674 u46 46)⟩,⟨(R Z1788 u39 39),Z5386,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,⟨Z3491,Z7063,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,Z7210,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4872 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5586,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u53 Z2810 53),(R Z6638 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4025 u78 78),(R Z7373 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨Z1290,(R (R Z5113 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z6781,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,Z4297,Z7477,Z546⟩,⟨Z1519,Z5251,Z1519,Z1519⟩,⟨Z2407,Z6206,Z2407,Z2407⟩,⟨Z3317,(R Z6914 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4708,(R Z7675 u111 111),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1833 4),Z5414,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,(R Z6416 u95 95),Z2669,Z2669⟩,⟨Z3574,(R Z7086 u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3830,Z7243,(R u4 Z151 4)⟩,⟨(R Z1070 u86 86),(R Z4892 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2058 103),Z5707,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2881 u64 64),(R (R Z6689 u46 46) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4134 u22 22) u86 86),Z7411,(R u4 Z345 4)⟩,⟨Z1335,(R (R Z5164 u22 22) u86 86),Z1335,Z1335⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z6819,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4354 u91 91),(R Z7533 u95 95),(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),Z5294,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2494 128),Z6256,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3375,(R Z6962 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4767 u22 22) u78 78) u86 86),Z7721,(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),(R Z5474 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,(R Z6480 u46 46),Z2715,Z2715⟩,⟨Z3606,(R Z7115 u111 111),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R (R Z7141 u46 46) u95 95),(R u1 Z9 1)⟩,⟨Z938,(R (R Z4804 u78 78) u91 91),(R (R Z7784 u95 95) u111 111),Z938⟩,⟨Z1951,(R Z5502 u91 91),Z1951,Z1951⟩,⟨(R u117 Z2741 117),Z6545,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3878,Z7294,(R u68 Z172 68)⟩,⟨Z1182,(R (R (R Z5073 u22 22) u86 86) u91 91),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5821,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2921 57),Z6737,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4181 u22 22) u86 86),Z7438,(R u65 Z415 65)⟩,⟨(R u60 Z1403 60),(R (R Z5189 u22 22) u86 86),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R Z2293 u124 124),Z6109,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6848 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z645,Z4511,(R Z7598 u95 95),Z645⟩,⟨(R Z1734 u42 42),Z5333,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2598,Z6318,Z2598,Z2598⟩,⟨Z3428,Z7046,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7189,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z4840 u78 78),(R Z7838 u46 46),(R u4 Z982 4)⟩,⟨Z1975,Z5564,Z1975,Z1975⟩,⟨(R u53 Z2759 53),(R Z6594 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,(R Z3985 u78 78),(R Z7344 u95 95),Z225⟩,⟨(R u57 Z1248 57),(R (R (R Z5096 u22 22) u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2177 106),Z5845,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2940 121),Z6762,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4239,(R (R Z7457 u46 46) u95 95),(R u106 Z470 106)⟩,⟨Z1479,(R Z5217 u91 91),Z1479,Z1479⟩,⟨(R Z2347 u111 111),(R Z6160 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3235 u64 64),Z6876,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4655,(R Z7654 u95 95),(R u79 Z733 79)⟩,⟨Z1799,Z5392,Z1799,Z1799⟩,⟨Z2647,(R Z6366 u95 95),Z2647,Z2647⟩,⟨Z3498,Z7069,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3792,Z7219,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,(R Z4877 u78 78),Z1018,Z1018⟩,⟨Z2042,Z5681,Z2042,Z2042⟩,⟨(R u117 Z2833 117),Z6654,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z310,(R Z4032 u78 78),Z7390,Z310⟩,⟨Z1305,(R (R Z5131 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2196,Z5962,Z2196,Z2196⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6786,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4310,(R Z7484 u46 46),(R u4 Z555 4)⟩,⟨(R u96 Z1530 96),Z5277,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6218 u46 46),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3331,(R Z6928 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4751 u22 22) u78 78) u86 86),(R (R Z7682 u46 46) u111 111),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R Z5423 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u60 Z2677 60),Z6428,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3581,(R Z7098 u95 95),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R Z7253 u46 46),(R u4 Z155 4)⟩,⟨Z1134,(R Z4897 u78 78),Z1134,Z1134⟩,⟨(R u103 Z2062 103),Z5792,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2893 128),(R Z6702 u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4144 u22 22) u86 86),Z7417,(R u4 Z352 4)⟩,⟨Z1339,(R (R Z5168 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2239,(R Z6018 u111 111),Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z6825 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4386,Z7568,(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5299,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2498,Z6266,Z2498,Z2498⟩,⟨Z3382,(R Z6968 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R Z887 u22 22),(R Z4780 u78 78),(R Z7736 u95 95),(R Z887 u22 22)⟩,⟨(R u117 Z1903 117),(R Z5480 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z6494,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3611,Z7122,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R Z7149 u111 111),(R u1 Z13 1)⟩,⟨Z950,(R (R Z4808 u78 78) u91 91),(R Z7789 u95 95),Z950⟩,⟨Z1962,Z5524,Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z6552,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R Z7298 u95 95),(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),(R (R Z5080 u22 22) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z6742,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4186 u22 22) u86 86),Z7442,(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),Z5196,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2313,Z6122,Z2313,Z2313⟩,⟨(R Z3183 u46 46),(R Z6854 u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z655,Z4606,(R (R Z7602 u95 95) u111 111),Z655⟩,⟨(R u106 Z1746 106),Z5354,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2605,Z6329,Z2605,Z2605⟩,⟨Z3456,Z7051,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,Z7194,(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z4844 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2009 103),Z5570,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2782 117),Z6610,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z250,(R Z4002 u78 78),Z7357,Z250⟩,⟨(R u121 Z1268 121),(R (R (R Z5101 u22 22) u86 86) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2181 106),Z5855,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2944 121),Z6768,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4252,Z7463,Z493⟩,⟨(R Z1496 u95 95),Z5226,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2380 106),Z6174,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u128 Z3293 128),Z6886,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4667,(R Z7658 u95 95),(R (R u79 Z753 79) u111 111)⟩,⟨(R u103 Z1808 103),Z5399,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,Z6382,Z2660,Z2660⟩,⟨Z3540,(R Z7073 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,(R Z7223 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4882 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2047,Z5688,Z2047,Z2047⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6662 u111 111),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4047 u78 78),Z7399,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1315,(R (R Z5136 u22 22) u86 86),Z1315,Z1315⟩,⟨Z2210,Z5978,Z2210,Z2210⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6790 u111 111),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4338 u91 91),Z7510,(R u4 Z563 4)⟩,⟨Z1564,Z5283,Z1564,Z1564⟩,⟨Z2463,Z6226,Z2463,Z2463⟩,⟨Z3351,(R Z6937 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4756 u22 22) u78 78) u86 86),(R Z7694 u111 111),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1854 68),(R Z5430 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u60 Z2684 60),(R Z6438 u111 111),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3589,Z7105,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R (R Z7261 u46 46) u95 95),(R u68 Z160 68)⟩,⟨Z1140,(R (R Z5057 u22 22) u86 86),Z1140,Z1140⟩,⟨Z2070,Z5800,Z2070,Z2070⟩,⟨(R u128 Z2899 128),Z6719,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4161 u22 22) u86 86),Z7423,(R u68 Z366 68)⟩,⟨Z1346,(R (R Z5173 u22 22) u86 86),Z1346,Z1346⟩,⟨(R u60 Z2248 60),Z6050,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6833,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z608,Z4407,Z7576,Z608⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5305,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6278 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3388,(R Z6992 u95 95),Z3388,Z3388⟩⟩,⟨⟨Z892,(R Z4785 u78 78),Z7754,Z892⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5484 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3633,Z7126,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R Z7160 u111 111),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),(R Z4814 u78 78),Z7803,(R Z967 u91 91)⟩,⟨Z1966,Z5531,Z1966,Z1966⟩,⟨(R u117 Z2750 117),Z6562,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3886,(R Z7304 u111 111),(R u65 Z206 65)⟩,⟨(R u96 Z1217 96),(R (R Z5084 u22 22) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2163 106),Z5831,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2932 121),Z6746,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4196 u91 91),Z7448,(R u65 Z431 65)⟩,⟨Z1447,Z5204,Z1447,Z1447⟩,⟨(R Z2320 u46 46),(R Z6136 u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3199 128),Z6863,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z663,Z4630,Z7633,Z663⟩,⟨(R u106 Z1755 106),Z5359,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2611,(R Z6336 u46 46),Z2611,Z2611⟩,⟨Z3472,Z7057,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R Z7199 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4868 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2022 103),Z5576,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2805 u86 86),Z6622,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4020 u78 78),(R Z7365 u95 95),(R Z277 u86 86)⟩,⟨(R u121 Z1280 121),(R (R Z5108 u22 22) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2185 106),Z5862,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6774,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z518 u15 15),Z4285,Z7472,(R Z518 u15 15)⟩,⟨Z1500,Z5231,Z1500,Z1500⟩,⟨(R u106 Z2391 106),Z6194,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6890,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4678,Z7665,(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u4 Z1825 4),Z5404,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6402,Z2665,Z2665⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3826,Z7232,(R u4 Z143 4)⟩,⟨(R u117 Z1064 117),(R Z4887 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2054 u39 39),Z5694,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6676 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4129 u22 22) u86 86) u91 91),Z7405,(R u4 Z335 4)⟩,⟨Z1322,(R (R Z5159 u22 22) u86 86),Z1322,Z1322⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z6804,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4344 u91 91),Z7520,(R u68 Z577 68)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5288,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6246,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3357,(R Z6942 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4762 u22 22) u78 78) u86 86),Z7706,(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),(R Z5450 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,Z6466,Z2704,Z2704⟩,⟨Z3595,Z7110,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3863,(R Z7275 u111 111),(R u68 Z164 68)⟩,⟨Z1167,(R (R Z5064 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2082,Z5809,Z2082,Z2082⟩,⟨(R u128 Z2903 128),Z6726,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4166 u22 22) u86 86),Z7428,(R u68 Z373 68)⟩,⟨Z1358,(R (R Z5178 u22 22) u86 86),Z1358,Z1358⟩,⟨(R Z2264 u42 42),Z6070,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6837,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z622 u15 15),Z4488,(R Z7584 u46 46),(R Z622 u15 15)⟩,⟨(R u1 Z1668 1),Z5312,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6286,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,Z6999,Z3415,Z3415⟩⟩,⟨⟨(R Z913 u86 86),(R Z4792 u78 78),(R Z7760 u111 111),(R Z913 u86 86)⟩,⟨Z1924,(R Z5489 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R Z6520 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3644,Z7132,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7138 u95 95),(R u1 Z5 1)⟩,⟨Z924,(R Z4798 u78 78),(R Z7771 u95 95),Z924⟩,⟨(R Z1948 u46 46),(R Z5497 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),Z6537,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3875,(R Z7283 u46 46),(R u68 Z169 68)⟩,⟨(R Z1179 u95 95),(R (R Z5069 u22 22) u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u57 Z2100 57),Z5817,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),Z6734,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4174 u22 22) u86 86),Z7434,(R u1 Z389 1)⟩,⟨Z1394,(R (R Z5185 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2275,(R Z6088 u46 46),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6844 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4505,(R Z7593 u46 46),(R u79 Z640 79)⟩,⟨Z1712,(R Z5326 u91 91),Z1712,Z1712⟩,⟨Z2581,Z6310,Z2581,Z2581⟩,⟨Z3424,(R (R Z7031 u46 46) u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7170 u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z4822 u78 78),(R Z7834 u111 111),(R u4 Z976 4)⟩,⟨Z1972,Z5559,Z1972,Z1972⟩,⟨(R u53 Z2755 53),(R (R Z6588 u46 46) u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z3978 u22 22) u78 78) u86 86),(R Z7334 u95 95),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5093 u22 22) u86 86) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2174 106),Z5839,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2937 121),Z6759,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4227,(R Z7454 u95 95),(R Z462 u42 42)⟩,⟨Z1471,(R Z5214 u91 91),Z1471,Z1471⟩,⟨(R Z2344 u111 111),Z6150,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3232 u64 64),(R Z6871 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z4645,(R Z7648 u46 46),(R Z675 u46 46)⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨Z2639,Z6354,Z2639,Z2639⟩,⟨Z3493,(R Z7064 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,(R Z7212 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4874 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5673,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u53 Z2817 53),(R Z6642 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4027 u78 78),(R Z7379 u46 46),(R Z304 u39 39)⟩,⟨Z1299,(R (R Z5114 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2191,Z5903,Z2191,Z2191⟩,⟨(R u121 Z2977 121),Z6782,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4298,(R Z7479 u46 46),(R u4 Z548 4)⟩,⟨(R (R Z1522 u22 22) u32 32),Z5254,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2413,Z6210,Z2413,Z2413⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R Z780 u15 15),Z4718,Z7676,(R Z780 u15 15)⟩,⟨(R u4 Z1834 4),Z5417,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6418,Z2670,Z2670⟩,⟨Z3575,(R Z7091 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R Z7244 u46 46),(R u4 Z152 4)⟩,⟨Z1129,(R Z4893 u78 78),Z1129,Z1129⟩,⟨(R u103 Z2059 103),Z5789,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2883 u64 64),(R (R Z6690 u46 46) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4136 u22 22) u86 86),Z7412,(R u4 Z346 4)⟩,⟨Z1336,(R (R Z5165 u22 22) u86 86),Z1336,Z1336⟩,⟨(R Z2236 u111 111),Z6010,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3015 57),(R Z6820 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4355 u91 91),(R (R Z7536 u95 95) u111 111),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5296,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2495,(R Z6258 u95 95),Z2495,Z2495⟩,⟨Z3376,Z6964,Z3376,Z3376⟩⟩,⟨⟨Z859,(R (R Z4769 u78 78) u91 91),(R Z7724 u111 111),Z859⟩,⟨(R u53 Z1888 53),(R Z5476 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2716 u124 124),(R Z6482 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3608,Z7116,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3718,(R (R Z7142 u95 95) u111 111),(R u1 Z10 1)⟩,⟨Z940,(R (R Z4805 u78 78) u91 91),(R Z7785 u95 95),Z940⟩,⟨Z1954,(R Z5504 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z6546,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3879,Z7295,(R u68 Z173 68)⟩,⟨Z1189,(R (R Z5074 u22 22) u86 86),Z1189,Z1189⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5822,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2922 57),Z6738,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4182 u22 22) u86 86),Z7439,(R u65 Z418 65)⟩,⟨(R u60 Z1404 60),(R (R Z5192 u22 22) u86 86),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R Z3180 u64 64),(R Z6850 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4590,(R Z7599 u95 95),(R Z650 u78 78)⟩,⟨Z1735,Z5336,Z1735,Z1735⟩,⟨Z2600,Z6322,Z2600,Z2600⟩,⟨Z3430,Z7047,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7190,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z4841 u78 78),(R (R Z7843 u46 46) u111 111),(R u4 Z984 4)⟩,⟨Z1976,Z5565,Z1976,Z1976⟩,⟨(R u53 Z2761 53),Z6602,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,(R Z3987 u78 78),(R Z7349 u46 46),Z228⟩,⟨(R u57 Z1250 57),(R (R (R Z5097 u22 22) u86 86) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2178 106),Z5848,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2941 121),Z6764,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4249,(R (R Z7458 u95 95) u111 111),(R u106 Z476 106)⟩,⟨Z1481,(R Z5218 u91 91),Z1481,Z1481⟩,⟨(R u106 Z2375 106),Z6162,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3237,(R (R Z6878 u46 46) u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z736 79),Z4656,(R Z7655 u95 95),(R u79 Z736 79)⟩,⟨(R u103 Z1802 103),Z5393,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2648,Z6370,Z2648,Z2648⟩,⟨Z3500,Z7070,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,Z7220,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R Z4878 u78 78),Z1023,Z1023⟩,⟨Z2044,Z5682,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6656,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4035 u78 78),(R (R Z7392 u46 46) u111 111),(R u79 Z315 79)⟩,⟨Z1310,(R (R Z5132 u22 22) u86 86),Z1310,Z1310⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R u121 Z2981 121),Z6787,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4333 u91 91),Z7491,(R u4 Z557 4)⟩,⟨Z1533,Z5278,Z1533,Z1533⟩,⟨Z2454,(R Z6220 u46 46),Z2454,Z2454⟩,⟨Z3337,Z6933,Z3337,Z3337⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4752 u22 22) u78 78) u86 86),(R Z7688 u95 95),(R Z784 u32 32)⟩,⟨(R u68 Z1848 68),(R Z5424 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u60 Z2680 60),Z6430,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3582,Z7100,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,(R Z7254 u111 111),(R u4 Z156 4)⟩,⟨Z1135,(R Z4899 u78 78),Z1135,Z1135⟩,⟨(R u103 Z2065 103),Z5796,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u128 Z2894 128),Z6713,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4154 u22 22) u86 86),Z7418,(R u4 Z353 4)⟩,⟨Z1340,(R (R Z5170 u22 22) u86 86),Z1340,Z1340⟩,⟨(R Z2240 u111 111),Z6022,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6826 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z595,Z4395,(R Z7569 u95 95),Z595⟩,⟨(R u96 Z1649 96),Z5301,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2499 128),Z6270,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3384,Z6972,Z3384,Z3384⟩⟩,⟨⟨Z888,(R Z4782 u78 78),(R (R Z7737 u46 46) u95 95),Z888⟩,⟨(R u117 Z1905 117),(R Z5481 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6496,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,Z7123,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,Z7150,(R u1 Z14 1)⟩,⟨Z956,(R (R Z4809 u78 78) u91 91),(R (R (R Z7791 u46 46) u95 95) u111 111),Z956⟩,⟨Z1963,Z5525,Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z6554 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,Z7301,(R u1 Z180 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5081 u22 22) u86 86),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u121 Z2125 121),Z5827,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),Z6743,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4187 u22 22) u86 86),(R Z7444 u95 95),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),Z5199,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2316 u46 46),Z6126,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3196 128),Z6858,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z657,Z4607,(R Z7623 u46 46),Z657⟩,⟨(R u106 Z1749 106),Z5356,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2607,Z6330,Z2607,Z2607⟩,⟨Z3469,Z7053,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7196,(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R Z4845 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2010 103),Z5571,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2784 117),(R Z6614 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4003 u78 78),(R Z7358 u46 46),(R Z251 u22 22)⟩,⟨(R u121 Z1270 121),(R (R Z5103 u22 22) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),Z5856,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2945 121),Z6769,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4266,Z7466,(R Z514 u15 15)⟩,⟨(R Z1497 u95 95),Z5227,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6887,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4671,Z7661,(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1815,Z5401,Z1815,Z1815⟩,⟨Z2661,(R Z6386 u46 46),Z2661,Z2661⟩,⟨Z3543,Z7074,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R Z7224 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4883 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2051 u39 39),Z5689,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2845 117),(R Z6664 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4122 u22 22) u86 86),Z7400,(R u103 Z323 103)⟩,⟨Z1317,(R (R Z5137 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2212,Z5982,Z2212,Z2212⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6791,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4341 u91 91),(R Z7513 u95 95),(R u4 Z564 4)⟩,⟨Z1566,Z5284,Z1566,Z1566⟩,⟨Z2472,Z6234,Z2472,Z2472⟩,⟨Z3352,Z6939,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4759 u22 22) u78 78) u86 86),(R Z7699 u95 95),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R Z5446 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,Z6442,Z2689,Z2689⟩,⟨Z3591,Z7107,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,Z7267,(R u68 Z161 68)⟩,⟨Z1146,(R (R (R Z5058 u22 22) u86 86) u91 91),Z1146,Z1146⟩,⟨Z2072,Z5801,Z2072,Z2072⟩,⟨(R u128 Z2900 128),Z6720,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4162 u22 22) u86 86),Z7424,(R u68 Z367 68)⟩,⟨Z1347,(R (R Z5174 u22 22) u86 86),Z1347,Z1347⟩,⟨(R u60 Z2252 60),Z6054,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6834,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z609,Z4478,Z7578,Z609⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5306,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6280 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3390,Z6995,Z3390,Z3390⟩⟩,⟨⟨Z899,(R Z4787 u78 78),(R Z7755 u46 46),Z899⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5486 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2727 53),Z6512,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3635,(R Z7128 u95 95),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7161,(R u65 Z20 65)⟩,⟨(R Z968 u91 91),(R Z4817 u78 78),Z7806,(R Z968 u91 91)⟩,⟨Z1967,Z5551,Z1967,Z1967⟩,⟨(R u117 Z2751 117),(R Z6570 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3943,Z7305,(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),(R (R Z5086 u22 22) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2164 106),Z5833,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2933 121),Z6751,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,Z4217,(R Z7449 u46 46),Z436⟩,⟨Z1450,Z5206,Z1450,Z1450⟩,⟨Z2321,Z6138,Z2321,Z2321⟩,⟨(R u128 Z3200 128),Z6864,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z664,Z4634,Z7637,Z664⟩,⟨Z1761,Z5362,Z1761,Z1761⟩,⟨Z2613,(R Z6338 u111 111),Z2613,Z2613⟩,⟨Z3475,Z7058,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,Z7200,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4869 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5580,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2806,Z6630,Z2806,Z2806⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4021 u78 78),(R (R Z7366 u46 46) u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1282 u91 91),(R (R Z5109 u22 22) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2186 106),Z5864,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6775 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u79 Z526 79),Z4287,Z7474,(R u79 Z526 79)⟩,⟨Z1506,Z5233,Z1506,Z1506⟩,⟨(R Z2398 u78 78),Z6196,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z6892 u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z758,Z4679,Z7667,Z758⟩,⟨(R u4 Z1827 4),Z5408,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6406,Z2666,Z2666⟩,⟨Z3548,(R Z7078 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R Z7235 u111 111),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R Z4888 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2055 u39 39),Z5700,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2859,(R Z6678 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4130 u22 22) u86 86) u91 91),Z7406,(R u4 Z339 4)⟩,⟨Z1326,(R (R Z5160 u22 22) u86 86),Z1326,Z1326⟩,⟨Z2224,(R Z5994 u95 95),Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6808,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4346 u91 91),(R Z7522 u95 95),(R u68 Z580 68)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5290,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6250,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3359,Z6944,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4763 u22 22) u78 78) u86 86),Z7707,(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),(R Z5452 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2705,Z6470,Z2705,Z2705⟩,⟨Z3596,Z7111,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,Z7278,(R u68 Z165 68)⟩,⟨Z1174,(R (R Z5065 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨Z2904,(R Z6727 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4167 u22 22) u86 86),Z7429,(R u68 Z378 68)⟩,⟨Z1363,(R (R Z5179 u22 22) u86 86),Z1363,Z1363⟩,⟨(R u106 Z2269 106),Z6074,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6839 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4489,(R Z7585 u111 111),(R Z623 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5313 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6294,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z7004 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z914,(R Z4793 u78 78),(R (R Z7763 u46 46) u111 111),Z914⟩,⟨Z1925,(R Z5490 u91 91),Z1925,Z1925⟩,⟨(R u53 Z2732 53),(R Z6524 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3645,(R Z7133 u46 46),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7139 u95 95),(R u1 Z7 1)⟩,⟨Z926,(R (R Z4799 u78 78) u91 91),(R Z7782 u95 95),Z926⟩,⟨(R Z1949 u46 46),(R Z5498 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2739 117),Z6538,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3876,(R (R Z7287 u46 46) u111 111),(R u68 Z170 68)⟩,⟨(R Z1180 u95 95),(R (R Z5071 u22 22) u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2102 57),Z5818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),Z6735,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4175 u22 22) u86 86),(R Z7435 u95 95),(R u1 Z392 1)⟩,⟨Z1396,(R (R Z5186 u22 22) u86 86),Z1396,Z1396⟩,⟨(R u106 Z2279 106),Z6094,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6845 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4506,(R Z7594 u111 111),(R u79 Z641 79)⟩,⟨Z1715,Z5328,Z1715,Z1715⟩,⟨Z2582,(R Z6314 u95 95),Z2582,Z2582⟩,⟨Z3425,Z7038,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R Z7184 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4824 u78 78),Z7835,(R u4 Z978 4)⟩,⟨Z1973,Z5560,Z1973,Z1973⟩,⟨(R u53 Z2756 53),(R (R Z6589 u95 95) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z3979 u22 22) u78 78) u86 86),(R Z7339 u46 46),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5094 u22 22) u86 86) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2175 106),Z5842,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2938 121),(R Z6760 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4230,(R Z7455 u95 95),(R Z464 u42 42)⟩,⟨Z1472,(R Z5215 u91 91),Z1472,Z1472⟩,⟨(R Z2345 u111 111),(R Z6154 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3233 u64 64),Z6872,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4649,(R Z7649 u111 111),(R Z677 u46 46)⟩,⟨(R Z1790 u39 39),Z5389,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2644,Z6358,Z2644,Z2644⟩,⟨Z3495,(R Z7065 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,Z7216,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4875 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5678,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u53 Z2819 53),(R Z6644 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4028 u78 78),(R Z7384 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1300,(R (R Z5129 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2193,Z5954,Z2193,Z2193⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6783,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4299,Z7481,(R u4 Z551 4)⟩,⟨(R (R Z1524 u22 22) u32 32),Z5256,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6212,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3321,Z6921,Z3321,Z3321⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4719,(R Z7678 u46 46),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1836 4),(R Z5419 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u60 Z2671 60),Z6422,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3577,Z7095,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R Z7248 u95 95),(R u4 Z153 4)⟩,⟨Z1130,(R Z4894 u78 78),Z1130,Z1130⟩,⟨(R u103 Z2060 103),Z5790,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2885 u64 64),(R (R Z6692 u46 46) u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4142 u22 22) u86 86),Z7413,(R u4 Z347 4)⟩,⟨Z1337,(R (R Z5166 u22 22) u86 86),Z1337,Z1337⟩,⟨(R Z2237 u111 111),(R Z6014 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3036 121),Z6822,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4368 u91 91),Z7555,(R u68 Z589 68)⟩,⟨(R u96 Z1646 96),Z5297,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2496 128),(R Z6260 u95 95),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3378,Z6966,Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4775 u78 78),(R Z7733 u95 95),Z864⟩,⟨(R u53 Z1891 53),(R Z5477 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2717 u124 124),(R Z6484 u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3609,Z7118,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R Z7143 u95 95),(R u1 Z11 1)⟩,⟨Z941,(R (R Z4806 u78 78) u91 91),(R (R Z7787 u46 46) u95 95),Z941⟩,⟨Z1959,(R Z5505 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2743 117),Z6548,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,Z7296,(R u68 Z174 68)⟩,⟨Z1192,(R (R Z5076 u22 22) u86 86),Z1192,Z1192⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5823,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2926 57),(R Z6739 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4184 u22 22) u86 86),(R Z7440 u46 46),(R u65 Z421 65)⟩,⟨(R u60 Z1409 60),(R Z5193 u91 91),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2308,Z6114,Z2308,Z2308⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6852 u46 46) u95 95),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z653,Z4596,(R Z7600 u95 95),Z653⟩,⟨(R u106 Z1743 106),Z5338,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2601,Z6326,Z2601,Z2601⟩,⟨Z3443,Z7048,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7191,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R Z4842 u78 78),(R (R Z7849 u46 46) u111 111),(R u4 Z986 4)⟩,⟨(R u103 Z2004 103),Z5566,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2780 117),Z6606,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z243,(R (R Z3989 u78 78) u91 91),(R Z7353 u95 95),Z243⟩,⟨(R u57 Z1253 57),(R (R (R Z5098 u22 22) u86 86) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2179 106),Z5849,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2942 121),Z6766,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4250,(R Z7459 u95 95),(R u106 Z482 106)⟩,⟨Z1490,(R Z5220 u91 91),Z1490,Z1490⟩,⟨Z2376,Z6170,Z2376,Z2376⟩,⟨(R u128 Z3242 128),(R Z6879 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4658,(R (R Z7656 u46 46) u95 95),(R u79 Z742 79)⟩,⟨(R u103 Z1803 103),Z5396,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2649,Z6374,Z2649,Z2649⟩,⟨Z3501,Z7071,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,Z7221,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4879 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2045,Z5686,Z2045,Z2045⟩,⟨(R u117 Z2836 117),(R Z6658 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4036 u78 78),(R Z7393 u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1311,(R (R Z5133 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6788,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4334 u91 91),(R Z7492 u95 95),(R u4 Z560 4)⟩,⟨(R u96 Z1539 96),Z5280,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2459,(R Z6222 u111 111),Z2459,Z2459⟩,⟨Z3339,Z6934,Z3339,Z3339⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R (R (R Z4753 u22 22) u78 78) u86 86) u91 91),Z7691,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1851 68),(R Z5427 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u60 Z2681 60),(R Z6434 u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3583,Z7101,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R Z7259 u95 95),(R u4 Z157 4)⟩,⟨Z1137,(R Z4900 u78 78),Z1137,Z1137⟩,⟨(R u103 Z2066 103),Z5797,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u128 Z2896 128),Z6716,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4158 u22 22) u86 86),(R Z7419 u46 46),(R u68 Z361 68)⟩,⟨Z1343,(R (R Z5171 u22 22) u86 86),Z1343,Z1343⟩,⟨(R Z2241 u111 111),Z6042,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3067 60),Z6829,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,Z4398,(R Z7574 u46 46),Z599⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5302,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2502 u111 111),Z6272,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3385,(R Z6978 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R Z889 u22 22),(R Z4783 u78 78),(R (R Z7738 u95 95) u111 111),(R Z889 u22 22)⟩,⟨(R u117 Z1907 117),(R Z5482 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6502,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,(R Z7124 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,Z7158,(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R (R Z4811 u78 78) u91 91),(R (R Z7792 u46 46) u95 95),(R Z964 u91 91)⟩,⟨Z1964,Z5528,Z1964,Z1964⟩,⟨(R u117 Z2748 117),(R Z6556 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,Z7302,(R u1 Z186 1)⟩,⟨(R u96 Z1213 96),(R (R Z5082 u22 22) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),(R Z6744 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4188 u22 22) u86 86),Z7445,(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),Z5200,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2318 u46 46),Z6129,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3197 128),(R Z6860 u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z658,Z4614,(R Z7624 u111 111),Z658⟩,⟨Z1750,Z5357,Z1750,Z1750⟩,⟨Z2608,Z6332,Z2608,Z2608⟩,⟨Z3470,Z7055,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7197,Z35⟩,⟨(R u68 Z999 68),(R Z4847 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2013 103),Z5572,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2785 117),(R Z6618 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4016 u78 78),(R Z7359 u111 111),(R Z254 u22 22)⟩,⟨(R u121 Z1271 121),(R (R Z5106 u22 22) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2183 106),Z5858,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2946,(R Z6770 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R Z515 u15 15),Z4268,Z7468,(R Z515 u15 15)⟩,⟨Z1498,Z5228,Z1498,Z1498⟩,⟨(R u106 Z2385 106),Z6186,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6888,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4674,(R Z7663 u46 46),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1818,Z5402,Z1818,Z1818⟩,⟨Z2662,(R Z6390 u111 111),Z2662,Z2662⟩,⟨Z3545,Z7075,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3809,Z7225,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4884 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2052 u39 39),Z5692,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6666,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R (R Z4124 u22 22) u86 86),Z7401,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1319,(R (R Z5157 u22 22) u86 86),Z1319,Z1319⟩,⟨Z2217,Z5986,Z2217,Z2217⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6798,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4342 u91 91),Z7516,(R u4 Z566 4)⟩,⟨Z1568,Z5285,Z1568,Z1568⟩,⟨(R (R Z2475 u46 46) u64 64),Z6238,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4760 u22 22) u78 78) u86 86),(R (R Z7701 u46 46) u95 95),(R u1 Z823 1)⟩,⟨(R u68 Z1859 68),(R Z5447 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z6450,Z2693,Z2693⟩,⟨Z3593,Z7108,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R Z7269 u111 111),(R u68 Z162 68)⟩,⟨Z1155,(R (R Z5059 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2073,Z5802,Z2073,Z2073⟩,⟨Z2901,(R Z6722 u95 95),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4163 u22 22) u86 86),(R Z7425 u95 95),(R u68 Z371 68)⟩,⟨Z1349,(R (R Z5176 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u60 Z2259 60),Z6058,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6835 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z618,Z4482,(R Z7579 u95 95),Z618⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6282 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,(R Z6997 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z905,(R Z4790 u78 78),(R Z7756 u111 111),Z905⟩,⟨(R u117 Z1914 117),(R Z5487 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7164 u111 111),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R Z4818 u78 78),Z7810,(R Z969 u91 91)⟩,⟨Z1968,Z5552,Z1968,Z1968⟩,⟨(R u117 Z2752 117),(R Z6580 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3950,(R Z7316 u46 46),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R (R Z5087 u22 22) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2166 106),Z5834,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2934 121),Z6752,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,Z4218,(R Z7450 u111 111),Z440⟩,⟨Z1453,Z5207,Z1453,Z1453⟩,⟨Z2328,Z6142,Z2328,Z2328⟩,⟨Z3204,(R Z6865 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z666,Z4636,Z7641,Z666⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨Z2623,(R Z6340 u111 111),Z2623,Z2623⟩,⟨Z3488,(R Z7059 u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,Z7205,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4870 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5582,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u53 Z2807 53),Z6632,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4023 u78 78),(R (R Z7367 u95 95) u111 111),(R (R Z280 u78 78) u86 86)⟩,⟨Z1288,(R (R Z5110 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u106 Z2187 106),Z5865,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2951 57),(R Z6776 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4288,(R Z7475 u46 46),(R u79 Z532 79)⟩,⟨Z1507,Z5234,Z1507,Z1507⟩,⟨Z2402,(R Z6200 u95 95),Z2402,Z2402⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6896,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z771,Z4686,Z7673,Z771⟩,⟨(R u4 Z1828 4),Z5411,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6410,Z2667,Z2667⟩,⟨Z3550,(R Z7079 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3828,Z7238,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R Z4889 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2056,Z5701,Z2056,Z2056⟩,⟨Z2878,(R Z6680 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4131 u22 22) u86 86) u91 91),(R Z7407 u46 46),(R u4 Z340 4)⟩,⟨Z1328,(R (R Z5161 u22 22) u86 86),Z1328,Z1328⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨(R u57 Z3012 57),(R Z6809 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4350 u91 91),(R Z7527 u46 46),(R u68 Z581 68)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5291,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2491,Z6252,Z2491,Z2491⟩,⟨Z3372,(R Z6950 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4764 u22 22) u78 78) u86 86),Z7718,(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),(R Z5453 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2713 u124 124),Z6474,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3601,Z7112,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R Z7279 u46 46),(R u68 Z166 68)⟩,⟨(R Z1176 u95 95),(R (R Z5066 u22 22) u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2905 128),Z6731,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4168 u22 22) u86 86),(R Z7430 u46 46),(R u68 Z379 68)⟩,⟨Z1364,(R (R Z5181 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u106 Z2270 106),Z6078,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6840,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4490,Z7586,(R u79 Z637 79)⟩,⟨(R u65 Z1692 65),(R Z5318 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6298,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R (R Z7005 u46 46) u95 95),Z3418,Z3418⟩⟩,⟨⟨(R Z915 u86 86),(R Z4794 u78 78),(R Z7764 u46 46),(R Z915 u86 86)⟩,⟨Z1937,(R Z5492 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6526,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3647,(R Z7134 u111 111),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R Z7140 u95 95),(R u1 Z8 1)⟩,⟨Z935,(R (R Z4801 u78 78) u91 91),(R (R Z7783 u46 46) u95 95),Z935⟩,⟨(R Z1950 u46 46),(R Z5501 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2740 117),Z6542,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3877,(R Z7290 u111 111),(R u68 Z171 68)⟩,⟨(R Z1181 u95 95),(R (R Z5072 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5819,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2920 57),Z6736,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4176 u22 22) u86 86),Z7436,(R u1 Z398 1)⟩,⟨(R u60 Z1398 60),(R (R Z5188 u22 22) u86 86),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u106 Z2281 106),Z6106,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3158,Z6846,Z3158,Z3158⟩⟩,⟨⟨Z644,Z4509,(R Z7597 u95 95),Z644⟩,⟨Z1724,Z5332,Z1724,Z1724⟩,⟨Z2585,(R Z6316 u95 95),Z2585,Z2585⟩,⟨Z3427,Z7042,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z7188,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R Z4825 u78 78),(R (R Z7837 u46 46) u111 111),(R u4 Z980 4)⟩,⟨Z1974,Z5562,Z1974,Z1974⟩,⟨(R u53 Z2758 53),(R (R Z6592 u95 95) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z3980 u22 22) u78 78) u86 86),Z7341,(R u65 Z219 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5095 u22 22) u86 86) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2176 106),Z5843,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2939 121),(R Z6761 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4238,(R Z7456 u95 95),(R Z466 u42 42)⟩,⟨Z1473,(R Z5216 u91 91),Z1473,Z1473⟩,⟨Z2346,(R Z6158 u111 111),Z2346,Z2346⟩,⟨(R Z3234 u64 64),(R Z6874 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4650,Z7650,(R u79 Z732 79)⟩,⟨(R u103 Z1796 103),Z5390,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2645,Z6362,Z2645,Z2645⟩,⟨Z3496,Z7068,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z7217,Z88⟩,⟨(R u68 Z1016 68),(R Z4876 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z5680,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6646,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4031 u78 78),(R Z7388 u46 46),(R (R Z307 u15 15) u39 39)⟩,⟨Z1302,(R (R Z5130 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2194,Z5958,Z2194,Z2194⟩,⟨(R u121 Z2979 121),(R Z6784 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4300,(R (R Z7483 u46 46) u111 111),(R u4 Z554 4)⟩,⟨(R u96 Z1527 96),Z5257,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6214,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3325,(R Z6923 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4720,(R Z7679 u111 111),(R (R Z782 u15 15) u32 32)⟩,⟨(R u4 Z1837 4),(R Z5422 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u60 Z2675 60),Z6426,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3579,Z7097,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,Z7251,(R u4 Z154 4)⟩,⟨Z1131,(R Z4896 u78 78),Z1131,Z1131⟩,⟨(R u103 Z2061 103),Z5791,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u128 Z2890 128),(R Z6694 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4143 u22 22) u86 86),(R Z7414 u95 95),(R u4 Z351 4)⟩,⟨Z1338,(R (R Z5167 u22 22) u86 86),Z1338,Z1338⟩,⟨(R Z2238 u111 111),(R Z6016 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3037 121),Z6823,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,Z7567,(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5298,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2497 128),Z6262,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3380,(R Z6967 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R Z885 u22 22),(R Z4776 u78 78),(R Z7735 u95 95),(R Z885 u22 22)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5479 u91 91),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2718 u124 124),Z6486,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3610,(R Z7119 u95 95),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,Z7146,(R u1 Z12 1)⟩,⟨Z944,(R (R Z4807 u78 78) u91 91),(R (R Z7788 u95 95) u111 111),Z944⟩,⟨Z1961,(R Z5508 u91 91),Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z6550,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,Z3881,Z7297,Z175⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5079 u22 22) u86 86),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u121 Z2121 121),Z5824,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),Z6740,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4185 u22 22) u86 86),(R Z7441 u111 111),(R u65 Z422 65)⟩,⟨(R u60 Z1410 60),Z5194,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2310,Z6118,Z2310,Z2310⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6853 u95 95) u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z654,Z4598,(R (R Z7601 u46 46) u95 95),Z654⟩,⟨Z1744,Z5339,Z1744,Z1744⟩,⟨Z2602,Z6328,Z2602,Z2602⟩,⟨Z3452,(R Z7049 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z7193 u95 95),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z4843 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2007 103),Z5568,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2781 117),Z6608,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z3993 u78 78),Z7356,(R Z249 u22 22)⟩,⟨(R u57 Z1254 57),(R (R (R Z5100 u22 22) u86 86) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2180 106),Z5852,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2943 121),Z6767,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4251,Z7462,(R Z487 u78 78)⟩,⟨(R Z1495 u95 95),(R Z5221 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2379 106),Z6172,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z6881 u111 111),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4665,(R (R Z7657 u95 95) u111 111),(R (R u79 Z752 79) u95 95)⟩,⟨Z1805,Z5398,Z1805,Z1805⟩,⟨Z2659,Z6378,Z2659,Z2659⟩,⟨Z3505,Z7072,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,Z7222,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4881 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2046,Z5687,Z2046,Z2046⟩,⟨(R u117 Z2843 117),(R Z6660 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4045 u78 78),Z7398,(R u79 Z321 79)⟩,⟨Z1312,(R (R Z5134 u22 22) u86 86),Z1312,Z1312⟩,⟨Z2207,Z5974,Z2207,Z2207⟩,⟨Z2999,(R Z6789 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R Z4337 u91 91),Z7501,(R u4 Z561 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5281,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2461,(R Z6224 u111 111),Z2461,Z2461⟩,⟨Z3341,Z6935,Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4754 u22 22) u78 78) u86 86),(R Z7693 u46 46),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1853 68),(R Z5429 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u60 Z2683 60),(R Z6436 u46 46),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3586,(R Z7103 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R Z7260 u95 95),(R u4 Z158 4)⟩,⟨Z1138,(R Z4903 u78 78),Z1138,Z1138⟩,⟨Z2068,Z5798,Z2068,Z2068⟩,⟨Z2897,Z6718,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4160 u22 22) u86 86),Z7421,(R u68 Z365 68)⟩,⟨Z1344,(R (R Z5172 u22 22) u86 86),Z1344,Z1344⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u60 Z3072 60),Z6831,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z606,Z4405,(R Z7575 u111 111),Z606⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5303,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6274,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,(R Z6979 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4784 u78 78) u91 91),(R Z7739 u95 95),(R Z890 u22 22)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5483 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3632,(R Z7125 u111 111),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R Z7159 u46 46),(R u1 Z16 1)⟩,⟨Z966,(R (R Z4812 u78 78) u91 91),(R (R Z7794 u95 95) u111 111),Z966⟩,⟨Z1965,Z5530,Z1965,Z1965⟩,⟨(R u117 Z2749 117),(R Z6560 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3885,(R Z7303 u46 46),(R u65 Z202 65)⟩,⟨(R u96 Z1216 96),(R (R Z5083 u22 22) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),(R Z6745 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4190,Z7447,(R u65 Z430 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5201,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2319 u46 46),Z6130,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 Z3198 128),Z6861,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z660,Z4626,(R (R Z7627 u46 46) u111 111),Z660⟩,⟨(R u106 Z1752 106),Z5358,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2610,(R Z6334 u46 46),Z2610,Z2610⟩,⟨Z3471,Z7056,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R Z7198 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4848 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2016 103),Z5573,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2787 117),(R Z6620 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4017 u78 78),(R Z7364 u95 95),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1279 121),(R (R Z5107 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2184 106),Z5859,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6773,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z517,Z4278,(R Z7470 u46 46),Z517⟩,⟨(R Z1499 u95 95),Z5229,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2386 106),Z6190,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6889,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4676,(R Z7664 u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u4 Z1822 4),Z5403,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6394,Z2663,Z2663⟩,⟨Z3546,Z7076,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3823,Z7228,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4885 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2053 u39 39),Z5693,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2847 117),(R Z6674 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,(R (R Z4126 u22 22) u86 86),(R Z7402 u95 95),Z334⟩,⟨Z1320,(R (R Z5158 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2219,Z5989,Z2219,Z2219⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6802 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4343 u91 91),(R Z7518 u46 46),(R u68 Z574 68)⟩,⟨Z1571,Z5287,Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),Z6242,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3355,Z6941,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4761 u22 22) u78 78) u86 86),(R (R Z7702 u95 95) u111 111),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R Z5449 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z6462,Z2698,Z2698⟩,⟨Z3594,(R Z7109 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R Z7274 u46 46),(R u68 Z163 68)⟩,⟨Z1161,(R (R Z5061 u22 22) u86 86),Z1161,Z1161⟩,⟨Z2076,Z5806,Z2076,Z2076⟩,⟨(R u128 Z2902 128),Z6725,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4164 u22 22) u86 86),Z7426,(R u68 Z372 68)⟩,⟨Z1353,(R (R Z5177 u22 22) u86 86),Z1353,Z1353⟩,⟨(R u60 Z2261 60),(R Z6066 u95 95),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6836 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z619,Z4483,Z7582,Z619⟩,⟨(R u1 Z1663 1),Z5309,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6284 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z6998 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R Z911 u86 86),(R Z4791 u78 78),(R Z7759 u46 46),(R Z911 u86 86)⟩,⟨(R u117 Z1917 117),(R Z5488 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),(R Z6518 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,Z7131,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R (R Z7167 u46 46) u111 111),(R u65 Z23 65)⟩,⟨Z970,(R Z4819 u78 78),(R (R Z7827 u46 46) u111 111),Z970⟩,⟨Z1970,Z5555,Z1970,Z1970⟩,⟨Z2753,(R Z6584 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z3954,(R Z7323 u95 95),(R u65 Z212 65)⟩,⟨(R Z1231 u86 86),(R (R (R Z5088 u22 22) u86 86) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2167 106),Z5837,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2935 121),Z6757,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z446,Z4219,Z7451,Z446⟩,⟨Z1469,(R Z5210 u91 91),Z1469,Z1469⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨Z3209,Z6869,Z3209,Z3209⟩⟩,⟨⟨Z669,Z4641,(R Z7643 u95 95),Z669⟩,⟨(R Z1787 u39 39),Z5385,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2634,Z6342,Z2634,Z2634⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,Z7209,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4871 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2026 103),Z5583,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2808 53),Z6634,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,(R Z4024 u78 78),(R Z7368 u95 95),Z281⟩,⟨Z1289,(R (R Z5111 u22 22) u86 86),Z1289,Z1289⟩,⟨(R u106 Z2188 106),Z5868,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2953 57),Z6780,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4290,(R Z7476 u111 111),(R Z543 u91 91)⟩,⟨Z1510,Z5250,Z1510,Z1510⟩,⟨Z2404,Z6202,Z2404,Z2404⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z6897 u46 46),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z773,Z4706,(R Z7674 u46 46),Z773⟩,⟨(R u4 Z1831 4),Z5413,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u60 Z2668 60),(R Z6414 u95 95),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3566,Z7080,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3829,Z7242,(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R Z4890 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2057 103),Z5704,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2880 u64 64),Z6682,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4132 u22 22) u86 86) u91 91),Z7409,(R u4 Z341 4)⟩,⟨Z1331,(R (R Z5163 u22 22) u86 86),Z1331,Z1331⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u57 Z3013 57),(R Z6814 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4351 u91 91),(R Z7528 u111 111),(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),Z5293,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2492 128),Z6254,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3373,Z6961,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4766 u22 22) u78 78) u86 86),(R Z7720 u111 111),(R u65 Z851 65)⟩,⟨Z1871,(R Z5473 u91 91),Z1871,Z1871⟩,⟨(R Z2714 u124 124),(R Z6478 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3603,(R Z7114 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R Z7280 u111 111),(R u68 Z167 68)⟩,⟨(R Z1177 u95 95),(R (R Z5067 u22 22) u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2097 57),Z5813,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2908,Z6732,Z2908,Z2908⟩⟩,⟨⟨Z384,(R (R Z4169 u22 22) u86 86),(R Z7431 u111 111),Z384⟩,⟨Z1365,(R (R Z5182 u22 22) u86 86),Z1365,Z1365⟩,⟨(R u106 Z2272 106),Z6082,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6842,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4494,(R Z7588 u95 95),(R u79 Z638 79)⟩,⟨(R u65 Z1700 65),(R Z5319 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6302,Z2560,Z2560⟩,⟨Z3420,(R (R Z7006 u95 95) u111 111),Z3420,Z3420⟩⟩,⟨⟨(R Z916 u86 86),(R Z4795 u78 78),(R Z7769 u95 95),(R Z916 u86 86)⟩,⟨(R Z1945 u46 46),(R Z5493 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2736 53),(R Z6534 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3649,Z7135,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34324 ok34324)
