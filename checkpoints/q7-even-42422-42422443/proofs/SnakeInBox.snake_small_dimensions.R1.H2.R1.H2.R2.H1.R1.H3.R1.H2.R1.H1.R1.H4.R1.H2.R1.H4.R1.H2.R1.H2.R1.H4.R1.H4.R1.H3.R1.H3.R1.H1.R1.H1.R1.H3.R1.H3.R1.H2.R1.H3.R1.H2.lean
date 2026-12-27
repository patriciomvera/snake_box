import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s17931 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258474139676) (lf 90117) (lf 90117)) (node (lf 105015240155279) (lf 999883789067042828) (lf 105015240155279) (lf 105015240155279)) (lf 138553297895628) (lf 3195173)) (node (node (lf 11476787339) (lf 837768493180338228) (lf 11476787339) (lf 11476787339)) (node (lf 1024045) (lf 120960239206480) (lf 1024045) (lf 1024045)) (lf 1859755) (lf 3391869)) (node (node (lf 963853893275631750) (lf 140754333827084) (lf 963853893275631750) (lf 963853893275631750)) (lf 6107553867) (lf 679987) (lf 837765197128482862)) (node (node (lf 8338730055520019054755) (lf 124807724531780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107603027) (lf 1108019664322756792) (lf 1035953267547095140))) (node (node (node (lf 1597579) (lf 1135019264605519900) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 936853185627815950) (lf 3959873587) (lf 3959873587)) (lf 1892579) (lf 3342661)) (node (node (lf 25840603766799) (lf 1135033558256894006) (lf 25840603766799) (lf 25840603766799)) (node (lf 14161600707) (lf 140752388145222) (lf 14161600707) (lf 14161600707)) (lf 16980484325) (lf 95666571690012)) (node (node (lf 50031738740763) (lf 15235219476) (lf 50031738740763) (lf 50031738740763)) (lf 121509793849485) (lf 1728691) (lf 1135006071204577332)) (node (node (lf 1035920284480454790) (lf 124808529952848) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 121510599237829) (lf 2089087) (lf 927828389891653660))) (node (node (node (lf 1171591) (lf 125351037239324) (lf 1171591) (lf 1171591)) (node (lf 134152768102578) (lf 122059749982228) (lf 134152768102578) (lf 134152768102578)) (lf 9076870068535266394278) (lf 3178841)) (node (node (lf 5435957261) (lf 9371900864724097204300) (lf 5435957261) (lf 5435957261)) (lf 127008023060679) (lf 17114718439) (lf 9060433948)) (node (node (lf 1302559) (lf 124809334931478) (lf 1302559) (lf 1302559)) (lf 12322920480632667160590) (lf 16443547861) (lf 1035930177802911802)) (node (node (lf 15637881001) (lf 124809469542470) (lf 15637881001) (lf 15637881001)) (lf 122609976631495) (lf 3260675) (lf 963864884028997660))) (node (node (node (lf 1253521) (lf 1135001672419295276) (lf 1253521) (lf 1253521)) (node (lf 1126004372998078634) (lf 120959031001114) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 909411) (lf 3457383)) (node (node (lf 12013756563) (lf 1022395190134030348) (lf 12013756563) (lf 12013756563)) (lf 5973352521) (lf 15906513073) (lf 86870344859678)) (node (node (lf 999886538786652302) (lf 1022431475628900388) (lf 999886538786652302) (lf 999886538786652302)) (lf 8781650092566125265038) (lf 17249001689) (lf 117656670437462)) (node (node (lf 95119232770189) (lf 140754334449752) (lf 95119232770189) (lf 95119232770189)) (lf 14564384981) (lf 3260687) (lf 1026916379263352860)))) (node (node (node (node (lf 155659) (lf 138546787041308) (lf 155659) (lf 155659)) (node (lf 8781505959783715651726) (lf 990910674673270796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 140202699514015) (lf 3424565)) (node (node (lf 7453250302387237781643) (lf 1135006070466150452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8388976669) (lf 17181671608) (lf 8388976669) (lf 8388976669)) (lf 9224444023323630321834) (lf 3506557)) (node (node (lf 204823) (lf 124806382075918) (lf 204823) (lf 204823)) (lf 13758980291) (lf 2007267) (lf 1144009971924451374)) (node (node (lf 99517413499043) (lf 127558583976040) (lf 99517413499043) (lf 99517413499043)) (lf 14430150867) (lf 1040507) (lf 1135033558861054054))) (node (node (node (lf 7158066364012550996100) (lf 116554675683356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170915) (lf 122060555796494) (lf 12148170915) (lf 12148170915)) (lf 57731139018789) (lf 3342663)) (node (node (lf 113810124972175) (lf 9298113878533520130106) (lf 113810124972175) (lf 113810124972175)) (node (lf 97926090784102505085681668) (lf 140752388227152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16980484269) (lf 98965106622492)) (node (node (lf 86871821664394) (lf 124808529051668) (lf 86871821664394) (lf 86871821664394)) (lf 130306155323533) (lf 8389566549) (lf 113258623778870)) (node (node (lf 2751782949) (lf 17181728958) (lf 2751782949) (lf 2751782949)) (lf 1098999269653364932) (lf 210015244730478) (lf 86867861291036))) (node (node (node (lf 335889) (lf 1135032458745249820) (lf 335889) (lf 335889)) (node (lf 1396180759362289702) (lf 990876590483390486) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 1621353597059530792) (lf 3342681)) (node (node (lf 14026940559) (lf 1135023662652194900) (lf 14026940559) (lf 14026940559)) (lf 8486430125394151096454) (lf 17114718383) (lf 125353251864604)) (node (node (lf 17044242358287) (lf 1022408385213284378) (lf 17044242358287) (lf 17044242358287)) (lf 114912858267791) (lf 8523800663) (lf 1144016568860000314)) (node (node (lf 11611234467) (lf 1022435876628267088) (lf 11611234467) (lf 11611234467)) (lf 9076798002144061571270) (lf 3383707) (lf 1035922479140667420))) (node (node (node (lf 1646745) (lf 8412553061706957799468) (lf 1646745) (lf 1646745)) (node (lf 9224227823600260169882) (lf 1153012775078117412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 614443) (lf 3457387)) (node (node (lf 83417800140907063963435012) (lf 1022407284762116108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 14027399367) (lf 17248690353) (lf 94566925910060)) (node (node (lf 253981) (lf 124806382272550) (lf 253981) (lf 253981)) (lf 101553310987325458780586000) (lf 16577667257) (lf 1144031962157006934)) (node (node (lf 792728653582860428) (lf 17181728988) (lf 792728653582860428) (lf 792728653582860428)) (lf 14564368537) (lf 3162391) (lf 98959670804508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963872580610506780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 140752387670028) (lf 11879702701) (lf 11879702701)) (lf 139652943691934) (lf 3522871)) (node (node (lf 81000833945388945089052676) (lf 9372080995515052818484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 140200551768223) (lf 140751448555600) (lf 140200551768223) (lf 140200551768223)) (lf 7315693613) (lf 3441023)) (node (node (lf 729113) (lf 124809469083662) (lf 729113) (lf 729113)) (lf 927853687049044106) (lf 2023651) (lf 918833288956182580)) (node (node (lf 8412490009117514285188) (lf 124809066774616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14430134419) (lf 2089211) (lf 1144052852743716988))) (node (node (node (lf 565253) (lf 1026938369496236060) (lf 565253) (lf 565253)) (node (lf 837768498751226002) (lf 120956614033428) (lf 837768498751226002) (lf 837768498751226002)) (lf 9003074085041039229124) (lf 3490127)) (node (node (lf 7600770206283894702214) (lf 102261024571450) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8412634141899923931268) (lf 140752388292696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927727) (lf 112159112134684)) (node (node (lf 1946378261) (lf 127558583386132) (lf 1946378261) (lf 1946378261)) (lf 8117504253868195217548) (lf 7852433461) (lf 125353251864630)) (node (node (lf 11879653543) (lf 124809335308356) (lf 11879653543) (lf 11879653543)) (lf 12618104419557713788950) (lf 140203773386943) (lf 1144001175226662940))) (node (node (node (lf 1106053) (lf 1144052852273938460) (lf 1106053) (lf 1106053)) (node (lf 12416622745) (lf 936853186164686870) (lf 12416622745) (lf 12416622745)) (lf 15638257865) (lf 3473755)) (node (node (lf 936845489248256140) (lf 9298194958719975735382) (lf 936845489248256140) (lf 936845489248256140)) (lf 1646665) (lf 16040927409) (lf 138547391594524)) (node (node (lf 105014032031887) (lf 1022435873004388378) (lf 105014032031887) (lf 105014032031887)) (lf 122609439694991) (lf 7986667575) (lf 1035940073407561804)) (node (node (lf 12550791339) (lf 1044959922079203408) (lf 12550791339) (lf 12550791339)) (lf 9076798002144061472918) (lf 3260681) (lf 95661135872028))) (node (node (node (lf 1006739467) (lf 1144008871808598060) (lf 1006739467) (lf 1006739467)) (node (lf 1024059) (lf 14765457584) (lf 1024059) (lf 1024059)) (lf 2056429) (lf 3359091)) (node (node (lf 1237015) (lf 124807321583628) (lf 1237015) (lf 1237015)) (lf 14564270277) (lf 1153052362329948336) (lf 954857687928700972)) (node (node (lf 794641) (lf 1022431475763118118) (lf 794641) (lf 794641)) (lf 14027448525) (lf 16443449529) (lf 125353386082394)) (node (node (lf 1062944631225090188) (lf 140754334580840) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1558312547386998810) (lf 3326231) (lf 954862082686615580)))) (node (node (node (node (lf 1138823) (lf 1035930175722176540) (lf 1138823) (lf 1138823)) (node (lf 11879686289) (lf 990876589946519566) (lf 11879686289) (lf 11879686289)) (lf 193520556769360) (lf 3350935)) (node (node (lf 774698310208405636) (lf 117654187327542) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 139650795946142) (lf 14899970238) (lf 139650795946142) (lf 139650795946142)) (lf 1941733) (lf 86870344319004)) (node (node (lf 118759605084310) (lf 124804904730644) (lf 118759605084310) (lf 118759605084310)) (lf 12249124497688531386380) (lf 2056403) (lf 1026919680013271092)) (node (node (lf 56628540203047) (lf 127558584041576) (lf 56628540203047) (lf 56628540203047)) (lf 64327403610133) (lf 9445872513900345131228) (lf 810734797835190300))) (node (node (node (lf 122887) (lf 6443188252) (lf 122887) (lf 122887)) (node (lf 101716973740197) (lf 12349472788) (lf 101716973740197) (lf 101716973740197)) (lf 108203214782563847118798918) (lf 3490133)) (node (node (lf 1140973581) (lf 1035930175722487866) (lf 1140973581) (lf 1140973581)) (lf 56630687948871) (lf 1958119) (lf 116557292929052)) (node (node (lf 1946329101) (lf 1022408384944848918) (lf 1946329101) (lf 1946329101)) (lf 1695823) (lf 2007221) (lf 139647037456438)) (node (node (lf 12416524453) (lf 140754334285892) (lf 12416524453) (lf 12416524453)) (lf 135804653084887) (lf 17249067261) (lf 837764092583575580))) (node (node (node (lf 1187973) (lf 7896161313535881281566) (lf 1187973) (lf 1187973)) (node (lf 11585104749883086422042) (lf 122060555862038) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1908905) (lf 3514795)) (node (node (lf 1812127763) (lf 1144040757645852768) (lf 1812127763) (lf 1812127763)) (lf 7047028807) (lf 17248919785) (lf 139647037456412)) (node (node (lf 122606218043535) (lf 124806382256164) (lf 122606218043535) (lf 122606218043535)) (lf 8781650092566125297862) (lf 17114783975) (lf 1026933973664432206)) (node (node (lf 1417261) (lf 124809469689944) (lf 1417261) (lf 1417261)) (lf 12691760790363645214744) (lf 3260685) (lf 954858784151683100))) (node (node (node (lf 10403029131) (lf 1144009971320225838) (lf 10403029131) (lf 10403029131)) (node (lf 434221) (lf 120960239140944) (lf 434221) (lf 434221)) (lf 2056431) (lf 3449251)) (node (node (lf 118208171548823) (lf 1022435872064864268) (lf 118208171548823) (lf 118208171548823)) (lf 15638143177) (lf 958547) (lf 1035922481221517356)) (node (node (lf 11476967587) (lf 140752723427366) (lf 11476967587) (lf 11476967587)) (lf 14027432081) (lf 15638143161) (lf 138547525812320)) (node (node (lf 97318524510375) (lf 122055186087948) (lf 97318524510375) (lf 97318524510375)) (lf 14832795852) (lf 3178785) (lf 1026919677798285340))))) (node (node (node (node (node (lf 548869) (lf 117653515976732) (lf 548869) (lf 548869)) (node (lf 131403519221903) (lf 1153006176397639692) (lf 131403519221903) (lf 131403519221903)) (lf 140202699579599) (lf 3211559)) (node (node (lf 13624270987) (lf 8412553066105004310580) (lf 13624270987) (lf 13624270987)) (node (lf 1024029) (lf 122059750834256) (lf 1024029) (lf 1024029)) (lf 2056395) (lf 3416479)) (node (node (lf 963857191877664902) (lf 124804099375118) (lf 963857191877664902) (lf 963857191877664902)) (lf 6107521091) (lf 111830139851395718072385586) (lf 95666437881902)) (node (node (lf 1351717) (lf 124808529838160) (lf 1351717) (lf 1351717)) (lf 6107619411) (lf 1153056760108089528) (lf 1135032459349426276))) (node (node (node (lf 1335443) (lf 1144026463994478620) (lf 1335443) (lf 1335443)) (node (lf 3691405347) (lf 122058542530574) (lf 3691405347) (lf 3691405347)) (lf 1859779) (lf 3162439)) (node (node (lf 43433863536651) (lf 1144052852273938486) (lf 43433863536651) (lf 43433863536651)) (node (lf 14161633475) (lf 122060556337232) (lf 14161633475) (lf 14161633475)) (lf 15906676941) (lf 98959536390149)) (node (node (lf 85231410240267290920763402) (lf 16845881364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 121510062301381) (lf 9224480056518695862450) (lf 1144013270325116980)) (node (node (lf 1035923583082487942) (lf 15235514558) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9003002018649834406084) (lf 1720444884832141422) (lf 954849988058529820))) (node (node (node (lf 1237127) (lf 126450683084828) (lf 1237127) (lf 1237127)) (node (lf 1098979476296319140) (lf 122060286918676) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9076870067985174806694) (lf 3211609)) (node (node (lf 663569) (lf 9372081008709192351820) (lf 663569) (lf 663569)) (lf 118211393151171) (lf 16040911055) (lf 8926265372)) (node (node (lf 2080595991) (lf 124809469149206) (lf 2080595991) (lf 2080595991)) (lf 122609573945547) (lf 16443547829) (lf 1035930177937129530)) (node (node (lf 3154485291) (lf 1044959921408114758) (lf 3154485291) (lf 3154485291)) (lf 135804653068487) (lf 3416479) (lf 94564040146972))) (node (node (node (lf 1384593) (lf 7896044227642150830124) (lf 1384593) (lf 1384593)) (node (lf 1126004372998078618) (lf 990910675612794906) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 909387) (lf 3539303)) (node (node (lf 14161240211) (lf 124803965157388) (lf 14161240211) (lf 14161240211)) (lf 7047094345) (lf 17248886993) (lf 1035914784640122910)) (node (node (lf 999903581552459926) (lf 1022435873675477028) (lf 999903581552459926) (lf 999903581552459926)) (lf 8781650092016033906830) (lf 17249001657) (lf 117656804655190)) (node (node (lf 97318390243469) (lf 15235530972) (lf 97318390243469) (lf 97318390243469)) (lf 14564384969) (lf 3326223) (lf 1035923578652311580)))) (node (node (node (node (lf 548875) (lf 918836583665713180) (lf 548875) (lf 548875)) (node (lf 8781505959783715618958) (lf 999917873928011788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 139652943757518) (lf 3408183)) (node (node (lf 1155085) (lf 1144013269855109172) (lf 1155085) (lf 1155085)) (node (lf 105015911243935) (lf 122059079794758) (lf 105015911243935) (lf 105015911243935)) (lf 1941613) (lf 3359103)) (node (node (lf 5972893719) (lf 1022424877082640398) (lf 5972893719) (lf 5972893719)) (lf 13758980235) (lf 2007251) (lf 98964972421172)) (node (node (lf 99517413531813) (lf 17181728944) (lf 99517413531813) (lf 99517413531813)) (lf 14295916739) (lf 1007707) (lf 1135033558995271782))) (node (node (node (lf 106501) (lf 1135023662652096540) (lf 106501) (lf 106501)) (node (lf 12148170899) (lf 140752253468686) (lf 12148170899) (lf 12148170899)) (lf 107598678076773038304280644) (lf 3375437)) (node (node (lf 113810124955787) (lf 963872580879171642) (lf 113810124955787) (lf 113810124955787)) (node (lf 117111747289283) (lf 122060556402776) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 8925921308)) (node (node (lf 102265185853586) (lf 124809065988116) (lf 102265185853586) (lf 102265185853586)) (lf 121509793800333) (lf 8389566517) (lf 116557158711350)) (node (node (lf 7046766631) (lf 1022425980218163268) (lf 7046766631) (lf 7046766631)) (lf 1761367) (lf 1720444884832141422) (lf 1026907583170199580))) (node (node (node (lf 598033) (lf 1144039658134208540) (lf 598033) (lf 598033)) (node (lf 1396180759362289686) (lf 999883789738131478) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 15638257893) (lf 3359067)) (node (node (lf 11879456909) (lf 9371981933915436531796) (lf 11879456909) (lf 11879456909)) (lf 8486466154191170060422) (lf 16040714415) (lf 126452763508764)) (node (node (lf 87421577519247) (lf 1022424877887946778) (lf 87421577519247) (lf 87421577519247)) (lf 122609573945487) (lf 8523800631) (lf 963882479369502796)) (node (node (lf 12550774955) (lf 124809335406672) (lf 12550774955) (lf 12550774955)) (lf 8191327264458147414166) (lf 3178761) (lf 1135001672419213340))) (node (node (node (lf 1646761) (lf 9297996777246626889772) (lf 1646761) (lf 1646761)) (node (lf 483381) (lf 140750240399398) (lf 483381) (lf 483381)) (lf 109412288176133264657432618) (lf 3506539)) (node (node (lf 83418980732527781374738436) (lf 1022408384273760268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 14564270279) (lf 1153052362330144976) (lf 837764097616855084)) (node (node (lf 794655) (lf 124807321796646) (lf 794655) (lf 794655)) (lf 12396576851988690042896) (lf 17248985321) (lf 8926265434)) (node (node (lf 1062946280693907620) (lf 17181728990) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 977398781112287384) (lf 3211543) (lf 837768490630152220)))) (node (node (node (node (lf 1138821) (lf 102260621656092) (lf 1138821) (lf 1138821)) (node (lf 11879702697) (lf 990874390923231246) (lf 11879702697) (lf 11879702697)) (lf 1144036915261587614) (lf 3391803)) (node (node (lf 81000834017453136398098436) (lf 963872580610506806) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015844126878) (lf 120960776126552) (lf 105015844126878) (lf 105015844126878)) (lf 8389501005) (lf 3473791)) (node (node (lf 12416393367) (lf 1044959917650018318) (lf 12416393367) (lf 12416393367)) (lf 1679437) (lf 2023635) (lf 927840488210939956)) (node (node (lf 8412526037914533249156) (lf 15235514552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 963886882651390098) (lf 2056379) (lf 1144052852877934716))) (node (node (node (lf 1155205) (lf 1035945568885194780) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 122056125661204) (lf 1482805) (lf 1482805)) (lf 9003074085041039229092) (lf 3178833)) (node (node (lf 7600842263877932630150) (lf 1026922976333479994) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8412670170696942895236) (lf 17181688028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523735119) (lf 112159246352412)) (node (node (lf 1946378253) (lf 17181728788) (lf 1946378253) (lf 1946378253)) (lf 8707800064226900869260) (lf 2072821) (lf 126452763508790)) (node (node (lf 12416524455) (lf 124809469526084) (lf 12416524455) (lf 12416524455)) (lf 122610110882003) (lf 9445881521099734106334) (lf 783720896249823260))) (node (node (node (lf 1187975) (lf 774706003769131038) (lf 1187975) (lf 1187975)) (node (lf 101716906541208) (lf 122058542596118) (lf 101716906541208) (lf 101716906541208)) (lf 1908965) (lf 3490139)) (node (node (lf 1204243) (lf 9371981935014948159574) (lf 1204243) (lf 1204243)) (lf 4899528773) (lf 17248936145) (lf 138546786828295)) (node (node (lf 122606218076303) (lf 124809334964250) (lf 122606218076303) (lf 122606218076303)) (lf 122609439662223) (lf 2089207) (lf 1135019265209892940)) (node (node (lf 11745452171) (lf 140752723771472) (lf 11745452171) (lf 11745452171)) (lf 1777753) (lf 3326217) (lf 837765192095219740))) (node (node (node (lf 1812045835) (lf 9298185928430976794668) (lf 1812045835) (lf 1812045835)) (node (lf 3959857197) (lf 14899675312) (lf 3959857197) (lf 3959857197)) (lf 1941707) (lf 3391859)) (node (node (lf 47832447049751) (lf 1022424876948422668) (lf 47832447049751) (lf 47832447049751)) (lf 15638012101) (lf 1153052362061512880) (lf 963864887183458348)) (node (node (lf 10625756948515482959888) (lf 1022435873809694758) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 14027448521) (lf 17248887001) (lf 138547391594586)) (node (node (lf 1062946280693858444) (lf 693631310173995020) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12765696388194831515674) (lf 3162395) (lf 963869282075574300)))) (node (node (node (node (lf 1204359) (lf 1135009369000722460) (lf 1204359) (lf 1204359)) (node (lf 797232803100295312) (lf 999883789201260558) (lf 797232803100295312) (lf 797232803100295312)) (lf 827491) (lf 3547567)) (node (node (lf 918813498284261508) (lf 1135024762163740726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4765294659) (lf 17181671614) (lf 4765294659) (lf 4765294659)) (lf 2072813) (lf 86870478536732)) (node (node (lf 1269787) (lf 124805575901204) (lf 1269787) (lf 1269787)) (lf 121510062301387) (lf 2056371) (lf 1026919680147488820)) (node (node (lf 88859811084653856798556166) (lf 17181728952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12544308436063486623812) (lf 1153060609606975724) (lf 86865042718748))) (node (node (node (lf 188423) (lf 125351037190172) (lf 188423) (lf 188423)) (node (lf 134702591025317) (lf 14765457428) (lf 134702591025317) (lf 134702591025317)) (lf 108203214782563847118798886) (lf 3408215)) (node (node (lf 139279) (lf 1135009369001033786) (lf 139279) (lf 139279)) (lf 98530627489893313900199942) (lf 2089199) (lf 117656670355484)) (node (node (lf 237589) (lf 1022424877619511318) (lf 237589) (lf 237589)) (lf 44535523106831) (lf 16980549861) (lf 954865384510095418)) (node (node (lf 15637749925) (lf 1022431477910601798) (lf 15637749925) (lf 15637749925)) (lf 122610110881943) (lf 17249067261) (lf 918828887084204060))) (node (node (node (lf 1253509) (lf 1134993975838244894) (lf 1253509) (lf 1253509)) (node (lf 105015911276715) (lf 140752253534230) (lf 105015911276715) (lf 105015911276715)) (lf 909421) (lf 3424613)) (node (node (lf 10403111059) (lf 1144052852273938528) (lf 10403111059) (lf 10403111059)) (lf 5436416069) (lf 15906709713) (lf 783713205506916382)) (node (node (lf 122608365592727) (lf 124806919127076) (lf 122608365592727) (lf 122608365592727)) (lf 8191291231262545068174) (lf 17114783959) (lf 1135020364721520718)) (node (node (lf 3020201997) (lf 138003609223256) (lf 3020201997) (lf 3020201997)) (lf 12691792317210438467608) (lf 3162383) (lf 963865983540641820))) (node (node (node (lf 11476770955) (lf 9372080992216517935150) (lf 11476770955) (lf 11476770955)) (node (lf 434205) (lf 120960776011864) (lf 434205) (lf 434205)) (lf 1958091) (lf 3187075)) (node (node (lf 118208171532435) (lf 124809334849548) (lf 118208171532435) (lf 118208171532435)) (lf 1663051) (lf 974947) (lf 1135001673023848492)) (node (node (lf 12013838499) (lf 140754334040102) (lf 12013838499) (lf 12013838499)) (lf 941365585509941392) (lf 1153056760913527000) (lf 139646433230853)) (node (node (lf 97318524510351) (lf 140746883760140) (lf 97318524510351) (lf 97318524510351)) (lf 16913244372) (lf 3211553) (lf 1035926877187244060))))) (node (node (node (node (node (lf 90119) (lf 6040240156) (lf 90119) (lf 90119)) (node (lf 8781505959783715651750) (lf 120959030886412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122609976598687) (lf 3457327)) (node (node (lf 11476885643) (lf 9297996781644673400884) (lf 11476885643) (lf 11476885643)) (node (lf 8389042221) (lf 122060287705176) (lf 8389042221) (lf 8389042221)) (lf 2056363) (lf 3441021)) (node (node (lf 963857191810515078) (lf 1022401787338113038) (lf 963857191810515078) (lf 963857191810515078)) (lf 6107521035) (lf 2023669) (lf 95666572099630)) (node (node (lf 55528894341157) (lf 124809066709080) (lf 55528894341157) (lf 55528894341157)) (lf 6107586627) (lf 1153055660596461752) (lf 1135032459483644004))) (node (node (node (lf 1597587) (lf 113256140750876) (lf 1597587) (lf 1597587)) (node (lf 3691405331) (lf 990910674807488526) (lf 3691405331) (lf 3691405331)) (lf 1859747) (lf 3211591)) (node (node (lf 81604190059559036492267526) (lf 9298077849736501100602) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1613893) (lf 1044956073788506192) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 98964972404764)) (node (node (lf 102815008776339) (lf 124807723646996) (lf 102815008776339) (lf 102815008776339)) (lf 114912724033677) (lf 2007157) (lf 102263507337270)) (node (node (lf 1035923583015338118) (lf 16846143678) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1098999269854716114) (lf 1720444884832141422) (lf 963857187447488540))) (node (node (node (lf 1368199) (lf 138546787385372) (lf 1368199) (lf 1368199)) (node (lf 134152566751396) (lf 14899970068) (lf 134152566751396) (lf 134152566751396)) (lf 1908841) (lf 3227993)) (node (node (lf 9731956877) (lf 963883576398102606) (lf 9731956877) (lf 9731956877)) (lf 127008023109831) (lf 16040911023) (lf 6442680327)) (node (node (lf 2080595983) (lf 1044959918186889238) (lf 2080595983) (lf 2080595983)) (lf 114912858300559) (lf 16443416757) (lf 1135009369605242938)) (node (node (lf 3959808043) (lf 140752723689542) (lf 3959808043) (lf 3959808043)) (lf 122609976533143) (lf 3514795) (lf 94564442800156))) (node (node (node (lf 1646737) (lf 837764094731173932) (lf 1646737) (lf 1646737)) (node (lf 1126004372998013082) (lf 122060555894810) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 909355) (lf 3211625)) (node (node (lf 945853788618670227) (lf 1022399588180606988) (lf 945853788618670227) (lf 945853788618670227)) (lf 7047159881) (lf 17248886961) (lf 1134993976442454046)) (node (node (lf 999903581552459918) (lf 1044959919126413348) (lf 999903581552459918) (lf 999903581552459918)) (lf 1712209) (lf 16577798361) (lf 1026938371710943318)) (node (node (lf 130304007577741) (lf 16846143708) (lf 130304007577741) (lf 130304007577741)) (lf 14564384921) (lf 3195157) (lf 1135002771930857500)))) (node (node (node (node (lf 548883) (lf 927843783054671900) (lf 548883) (lf 548883)) (node (lf 8781505959233624260750) (lf 122060555780108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 122609909481630) (lf 3424567)) (node (node (lf 42334217805837) (lf 9298185932829023305780) (lf 42334217805837) (lf 42334217805837)) (node (lf 140200551866543) (lf 120960239255632) (lf 140200551866543) (lf 140200551866543)) (lf 8389501029) (lf 3383707)) (node (node (lf 204821) (lf 1022431474152505358) (lf 204821) (lf 204821)) (lf 13893198019) (lf 2007219) (lf 837768495663366196)) (node (node (lf 125906229502117) (lf 17181925552) (lf 125906229502117) (lf 125906229502117)) (lf 14295916691) (lf 1007675) (lf 1144040758115811430))) (node (node (node (lf 172037) (lf 1144030862041055260) (lf 172037) (lf 172037)) (node (lf 12550824099) (lf 140752387686414) (lf 12550824099) (lf 12550824099)) (lf 107598678076773038304280612) (lf 3457357)) (node (node (lf 113811198828687) (lf 963872581281824826) (lf 113811198828687) (lf 113811198828687)) (node (lf 117111747322053) (lf 1044956074325377112) (lf 117111747322053) (lf 117111747322053)) (lf 8523735143) (lf 9060139036)) (node (node (lf 102265185853578) (lf 15235514388) (lf 102265185853578) (lf 102265185853578)) (lf 130306960629901) (lf 7852564565) (lf 117656670355510)) (node (node (lf 7046766629) (lf 1022431477776384068) (lf 7046766629) (lf 7046766629)) (lf 48934106488855) (lf 141304358756543) (lf 1035914782559158300))) (node (node (node (lf 335897) (lf 1135033558256893980) (lf 335897) (lf 335897)) (node (lf 11437512780695877238806) (lf 1153006177068728342) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1908967) (lf 3391835)) (node (node (lf 14026940557) (lf 9372081013107238862932) (lf 14026940557) (lf 14026940557)) (lf 8486466157489772093574) (lf 17248936169) (lf 126452897726492)) (node (node (lf 105014032031895) (lf 1022425977399590938) (lf 105014032031895) (lf 105014032031895)) (lf 122609439695047) (lf 7986798679) (lf 112159112298572)) (node (node (lf 11611234443) (lf 124809469624400) (lf 11611234443) (lf 11611234443)) (lf 9076798002144061571222) (lf 3211529) (lf 1144008871808172060))) (node (node (node (lf 7379454317793767374980) (lf 1026915279752134700) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 483373) (lf 1153029267886997542) (lf 483373) (lf 483373)) (lf 1958125) (lf 3285391)) (node (node (lf 83418980840614172431630340) (lf 124806382059532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 15638012103) (lf 1153052362330144944) (lf 837764097751072812)) (node (node (lf 794653) (lf 1022424878693253158) (lf 794653) (lf 794653)) (lf 12396644407632502259728) (lf 17248985305) (lf 9060483162)) (node (node (lf 8707655931444491223180) (lf 17181925598) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1558312547387064394) (lf 3227927) (lf 918833285130780700)))) (node (node (node (node (lf 1204357) (lf 102261024309276) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 999881590177972238) (lf 11879702673) (lf 11879702673)) (lf 1144036915261587614) (lf 3506491)) (node (node (lf 112711552835723) (lf 1135020364117164086) (lf 112711552835723) (lf 112711552835723)) (node (lf 139650796044462) (lf 122060287754328) (lf 139650796044462) (lf 139650796044462)) (lf 8389500973) (lf 3506559)) (node (node (lf 14563877015) (lf 140752723230734) (lf 14563877015) (lf 14563877015)) (lf 44535388872717) (lf 2023603) (lf 954862085975212084)) (node (node (lf 1368103) (lf 15235530936) (lf 1368103) (lf 1368103)) (lf 1744981) (lf 2072701) (lf 774706000279355420))) (node (node (node (lf 1351813) (lf 1135024762163740700) (lf 1351813) (lf 1351813)) (node (lf 3557072917) (lf 140747823333396) (lf 3557072917) (lf 3557072917)) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 7600842271574581174406) (lf 1135009369000984634) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8412670172895966150788) (lf 8523735087) (lf 113258757996572)) (node (node (lf 237595) (lf 17181925396) (lf 237595) (lf 237595)) (lf 8707854109071898132620) (lf 2007269) (lf 138547391594550)) (node (node (lf 15637749927) (lf 1044959921273897028) (lf 15637749927) (lf 15637749927)) (lf 119311441748167) (lf 9445881521099734106302) (lf 810742494416699420))) (node (node (node (lf 1253511) (lf 810734800788160542) (lf 1253511) (lf 1253511)) (node (lf 1531963) (lf 990910675344359446) (lf 1531963) (lf 1531963)) (lf 15638241481) (lf 3375457)) (node (node (lf 1543675923) (lf 138546787385434) (lf 1543675923) (lf 1543675923)) (lf 5436416071) (lf 17248936113) (lf 138547525812252)) (node (node (lf 122608365592731) (lf 1044959918455324698) (lf 122608365592731) (lf 122608365592731)) (lf 131405532684431) (lf 2023655) (lf 1144026464464650316)) (node (node (lf 12550758563) (lf 140754334384208) (lf 12550758563) (lf 12550758563)) (lf 53332287348821) (lf 3195149) (lf 918829986595848220))) (node (node (node (lf 1812062219) (lf 9371900848231422787630) (lf 1812062219) (lf 1812062219)) (node (lf 8389091381) (lf 14765506736) (lf 8389091381) (lf 8389091381)) (lf 1941675) (lf 3424627)) (node (node (lf 84022336846697872777953286) (lf 1022425976460066828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14564335817) (lf 1153051262549885104) (lf 94566926204972)) (node (node (lf 2617548835) (lf 124809469280294) (lf 2617548835) (lf 2617548835)) (lf 14027448465) (lf 17248886969) (lf 139647037456474)) (node (node (lf 1433647) (lf 104463000043532) (lf 1433647) (lf 1433647)) (lf 139103053717709) (lf 3244315) (lf 98962086723612)))) (node (node (node (node (lf 1204363) (lf 1144016568389681180) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1153006176531857422) (lf 1466419) (lf 1466419)) (lf 843875) (lf 3195205)) (node (node (lf 918828891447050372) (lf 1144031961552699446) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 13356277955) (lf 17181687998) (lf 13356277955) (lf 13356277955)) (lf 1941709) (lf 94566925828124)) (node (node (lf 50029859676187) (lf 124805710135316) (lf 50029859676187) (lf 50029859676187)) (lf 114912724082829) (lf 1859795) (lf 1035926879268028468)) (node (node (lf 783718705347707014) (lf 17181925560) (lf 783718705347707014) (lf 783718705347707014)) (lf 12544308436063486623764) (lf 1153060609606975708) (lf 837756396002066460))) (node (node (node (lf 319495) (lf 138546787336220) (lf 319495) (lf 319495)) (node (lf 101167217918116) (lf 14765506580) (lf 101167217918116) (lf 101167217918116)) (lf 108203214782563297027211302) (lf 3424599)) (node (node (lf 5435957263) (lf 9298185936127558189114) (lf 5435957263) (lf 5435957263)) (lf 98531217821732469624815622) (lf 1958095) (lf 117656804573212)) (node (node (lf 237581) (lf 1022431474689376278) (lf 237581) (lf 237581)) (lf 12322920481182758551622) (lf 16980549845) (lf 1026922978548154426)) (node (node (lf 12416589993) (lf 1022435875957178438) (lf 12416589993) (lf 12416589993)) (lf 135804250415303) (lf 2105599) (lf 927836086473162780))) (node (node (node (lf 1384581) (lf 810742497369554988) (lf 1384581) (lf 1384581)) (node (lf 105015911276699) (lf 140752387751958) (lf 105015911276699) (lf 105015911276699)) (lf 893027) (lf 3457381)) (node (node (lf 12013723795) (lf 9372081021903331885156) (lf 12013723795) (lf 12013723795)) (lf 5973286981) (lf 17248919761) (lf 810734803271188510)) (node (node (lf 122608365592719) (lf 1022424878559035428) (lf 122608365592719) (lf 122608365592719)) (lf 8781587041621250719886) (lf 16577781975) (lf 1144027564110495822)) (node (node (lf 97318390292645) (lf 1044959922616074328) (lf 97318390292645) (lf 97318390292645)) (lf 12691792317210304249880) (lf 3211535) (lf 95663551791132))) (node (node (node (lf 13624254603) (lf 7896044232040197341236) (lf 13624254603) (lf 13624254603)) (node (lf 1024053) (lf 14899970224) (lf 1024053) (lf 1024053)) (lf 1958059) (lf 3219847)) (node (node (lf 711652314142883974) (lf 124809469067276) (lf 711652314142883974) (lf 711652314142883974)) (lf 5302231115) (lf 974931) (lf 1135001673158066220)) (node (node (lf 11476983971) (lf 15235219632) (lf 11476983971) (lf 11476983971)) (lf 1728595) (lf 1153056760913526968) (lf 139646903238752)) (node (node (lf 105015240155303) (lf 855768600991186956) (lf 105015240155303) (lf 105015240155303)) (lf 16913244364) (lf 3244321) (lf 1135006070465789980))))) (node (node (node (node (node (lf 548871) (lf 6442893340) (lf 548871) (lf 548871)) (node (lf 8781442908838841073806) (lf 122058542514188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 140202699579551) (lf 3522863)) (node (node (lf 13624369291) (lf 9371900851529957670964) (lf 13624369291) (lf 13624369291)) (node (lf 8389042205) (lf 14899970232) (lf 8389042205) (lf 8389042205)) (lf 1663147) (lf 3473789)) (node (node (lf 1677910037) (lf 1022408384407977998) (lf 1677910037) (lf 1677910037)) (lf 13893214411) (lf 2056437) (lf 1144009971790233646)) (node (node (lf 88253503491431971867082756) (lf 15235514544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6107586579) (lf 1024123) (lf 1144039658738401380))) (node (node (node (lf 1597603) (lf 1135020364117164060) (lf 1597603) (lf 1597603)) (node (lf 12550840499) (lf 999917874062229518) (lf 12550840499) (lf 12550840499)) (lf 1876069) (lf 3260743)) (node (node (lf 81605370651179753903570950) (lf 927843784262795322) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 55531042086981) (lf 140752254009424) (lf 55531042086981) (lf 55531042086981)) (lf 16980484301) (lf 98959536390151)) (node (node (lf 102815008776331) (lf 124807857881108) (lf 102815008776331) (lf 102815008776331)) (lf 121510062301325) (lf 8389566565) (lf 112159112134710)) (node (node (lf 1384489) (lf 127558584090728) (lf 1384489) (lf 1384489)) (lf 1098997070630109380) (lf 210015244730486) (lf 86867458637852))) (node (node (node (lf 1630343) (lf 139646433230876) (lf 1630343) (lf 1630343)) (node (lf 134152768102564) (lf 17181671444) (lf 134152768102564) (lf 134152768102564)) (lf 57731273498665) (lf 3277145)) (node (node (lf 11879456911) (lf 1135020364117311566) (lf 11879456911) (lf 11879456911)) (lf 7896134315035445444742) (lf 17114718415) (lf 9060483100)) (node (node (lf 2080563215) (lf 140754333909014) (lf 2080563215) (lf 2080563215)) (lf 122609573945543) (lf 8523800679) (lf 1135009369739460666)) (node (node (lf 11745468587) (lf 140754334302278) (lf 11745468587) (lf 11745468587)) (lf 135804653068439) (lf 3547567) (lf 1026915279751708700))) (node (node (node (lf 1384601) (lf 837764095133827116) (lf 1384601) (lf 1384601)) (node (lf 1126002723126591642) (lf 140752253567002) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 811083) (lf 3391851)) (node (node (lf 46732801187861) (lf 1022401787203895308) (lf 46732801187861) (lf 46732801187861)) (lf 13490512069) (lf 15638077617) (lf 810742499852582956)) (node (node (lf 999903581552427150) (lf 140754334023716) (lf 999903581552427150) (lf 999903581552427150)) (lf 53331750412365) (lf 16577798329) (lf 1135024762768031830)) (node (node (lf 130303739076749) (lf 127558584336488) (lf 130303739076749) (lf 130303739076749)) (lf 14564368585) (lf 3277077) (lf 1144009971319816220)))) (node (node (node (node (lf 548899) (lf 954865381221548060) (lf 548899) (lf 548899)) (node (lf 97318524526737) (lf 140752253452300) (lf 97318524526737) (lf 97318524526737)) (lf 139652943757470) (lf 3473719)) (node (node (lf 80999653353768227677749252) (lf 9371972909123995729972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 140200551866527) (lf 122059750883408) (lf 140200551866527) (lf 140200551866527)) (lf 7315693645) (lf 3408255)) (node (node (lf 5972893717) (lf 124809334865934) (lf 5972893717) (lf 5972893717)) (lf 13893197963) (lf 2056439) (lf 837768495797583924)) (node (node (lf 6641602578041397330052) (lf 124807724597316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14430134467) (lf 2072827) (lf 1144040758250029158))) (node (node (node (lf 303109) (lf 117654187327516) (lf 303109) (lf 303109)) (node (lf 12550824083) (lf 104463939616788) (lf 12550824083) (lf 12550824083)) (lf 107598678076771388835266596) (lf 3457359)) (node (node (lf 6420178585566483398790) (lf 8412679170193105797178) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 125908377247941) (lf 140752254074968) (lf 125908377247941) (lf 125908377247941)) (lf 7449927759) (lf 102263507337244)) (node (node (lf 102264984453258) (lf 15235530772) (lf 102264984453258) (lf 102264984453258)) (lf 8707854109071898132676) (lf 7852564533) (lf 8926216246)) (node (node (lf 11342766245) (lf 1022435875822960708) (lf 11342766245) (lf 11342766245)) (lf 12618104419557713788998) (lf 140204310257855) (lf 1134993975837704220))) (node (node (node (lf 79791760605869320014184452) (lf 1144040757645852700) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416622761) (lf 120958091444246) (lf 12416622761) (lf 12416622761)) (lf 15638257865) (lf 3440987)) (node (node (lf 14027202705) (lf 1135024762163822678) (lf 14027202705) (lf 14027202705)) (lf 8486466157489704943750) (lf 16040927441) (lf 138546786828293)) (node (node (lf 122606218076311) (lf 1022431474957811738) (lf 122606218076311) (lf 122606218076311)) (lf 113813078204559) (lf 7986798647) (lf 1026932874152804428)) (node (node (lf 11745452195) (lf 138003609157712) (lf 11745452195) (lf 11745452195)) (lf 9076770979996205891734) (lf 3227913) (lf 810743593928343580))) (node (node (node (lf 1138699) (lf 1135001672419639340) (lf 1138699) (lf 1138699)) (node (lf 483357) (lf 990910676418101286) (lf 483357) (lf 483357)) (lf 1941731) (lf 3482023)) (node (node (lf 83418980840616371656237060) (lf 124806918930444) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 14027399365) (lf 1071986469257216176) (lf 927836090164428844)) (node (node (lf 794649) (lf 1022425978204897318) (lf 794649) (lf 794649)) (lf 12396644407632368042000) (lf 17248985273) (lf 125353251864666)) (node (node (lf 1062946280693907596) (lf 140753059471464) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1558312547387064346) (lf 3277079) (lf 927840484519739420)))) (node (node (node (node (lf 1335429) (lf 1026922976333217820) (lf 1335429) (lf 1335429)) (node (lf 11879686313) (lf 1153003977508569102) (lf 11879686313) (lf 11879686313)) (lf 6510288977) (lf 3522875)) (node (node (lf 112711552868493) (lf 1144030862041055286) (lf 112711552868493) (lf 112711552868493)) (node (lf 139650796044446) (lf 140751985426520) (lf 139650796044446) (lf 139650796044446)) (lf 7315497005) (lf 3539327)) (node (node (lf 14564139161) (lf 140754333843470) (lf 14564139161) (lf 14564139161)) (lf 12249124497688531386436) (lf 2056419) (lf 98964972716084)) (node (node (lf 30239724216359) (lf 16846143672) (lf 30239724216359) (lf 30239724216359)) (lf 48933972254741) (lf 1711436586065756268) (lf 783713199668314140))) (node (node (node (lf 1613957) (lf 1144031961552699420) (lf 1613957) (lf 1613957)) (node (lf 11363716796102272647188) (lf 140748494503956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 57731273252903) (lf 3342673)) (node (node (lf 1187857) (lf 1144016568389943354) (lf 1187857) (lf 1187857)) (lf 1630279) (lf 7449731119) (lf 116553869918215)) (node (node (lf 1946378261) (lf 1022401787874983958) (lf 1946378261) (lf 1946378261)) (lf 8707854109071898083468) (lf 2007253) (lf 139646903238710)) (node (node (lf 11879653541) (lf 140752723673156) (lf 11879653541) (lf 11879653541)) (lf 122610110881991) (lf 9408965512754617893054) (lf 94561624227868))) (node (node (node (lf 1646727) (lf 9297996769550045495326) (lf 1646727) (lf 1646727)) (node (lf 3959840795) (lf 999917874599100438) (lf 3959840795) (lf 3959840795)) (lf 1908937) (lf 3490145)) (node (node (lf 1812111379) (lf 139646433230938) (lf 1812111379) (lf 1812111379)) (lf 5973286983) (lf 16040730801) (lf 139646903238684)) (node (node (lf 105014031999119) (lf 1022408385884373028) (lf 105014031999119) (lf 105014031999119)) (lf 131406606491791) (lf 2023639) (lf 963883579015348302)) (node (node (lf 12550758539) (lf 124809335472216) (lf 12550758539) (lf 12550758539)) (lf 103971162662587912732344344) (lf 3244301) (lf 927837185984806940))) (node (node (node (lf 9597722763) (lf 9371909855430677545006) (lf 9597722763) (lf 9597722763)) (node (lf 8389091373) (lf 120959568052294) (lf 8389091373) (lf 8389091373)) (lf 1958115) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 1022431474018287628) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15638077641) (lf 974965) (lf 1026915281966759980)) (node (node (lf 11208532131) (lf 1044959919260631078) (lf 11208532131) (lf 11208532131)) (lf 14027432137) (lf 17248755897) (lf 138547391594592)) (node (node (lf 1360147563759878182) (lf 120955674460172) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 138553297895628) (lf 3277083) (lf 98962489376796)))) (node (node (node (node (lf 1335435) (lf 112156629106716) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 120958091378702) (lf 3691421747) (lf 3691421747)) (lf 1876195) (lf 3260741)) (node (node (lf 918828891648401540) (lf 139646433230902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 13624729795) (lf 140752253927494) (lf 13624729795) (lf 13624729795)) (lf 1941677) (lf 95666437472284)) (node (node (lf 50031738724379) (lf 15235153940) (lf 50031738724379) (lf 50031738724379)) (lf 121509793849541) (lf 1859763) (lf 1135006071070359604)) (node (node (lf 8486285992611741450374) (lf 124807724646468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 121510330785989) (lf 1139548161054703836) (lf 918821190502694940))) (node (node (node (lf 581639) (lf 139646433181724) (lf 581639) (lf 581639)) (node (lf 1098979476296319140) (lf 14899724308) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9076870068535266394310) (lf 3490135)) (node (node (lf 139277) (lf 9372080998813587701818) (lf 139277) (lf 139277)) (lf 98531217821735768226848774) (lf 1958063) (lf 8926216220)) (node (node (lf 1946329101) (lf 1022435872735952918) (lf 1946329101) (lf 1946329101)) (lf 12322920481182758551566) (lf 16980549813) (lf 1026922978682372154)) (node (node (lf 15637815465) (lf 124809335324742) (lf 15637815465) (lf 15637815465)) (lf 119311441649815) (lf 2105597) (lf 954857684640038940))) (node (node (node (lf 1646725) (lf 9371756731943835041836) (lf 1646725) (lf 1646725)) (node (lf 105015911211163) (lf 120958091477018) (lf 105015911211163) (lf 105015911211163)) (lf 893003) (lf 3424615)) (node (node (lf 14161207443) (lf 9372081023002843512934) (lf 14161207443) (lf 14161207443)) (lf 7047028805) (lf 17248919729) (lf 86870344515614)) (node (node (lf 855771350710796430) (lf 1022425978070679588) (lf 855771350710796430) (lf 855771350710796430)) (lf 8781650092566125297806) (lf 17249001705) (lf 116557158760532)) (node (node (lf 97318390292621) (lf 140752723837016) (lf 97318390292621) (lf 97318390292621)) (lf 119311441764553) (lf 3244303) (lf 95663954444316))) (node (node (node (lf 10403045515) (lf 837768492777685044) (lf 10403045515) (lf 10403045515)) (node (lf 368669) (lf 17181687984) (lf 368669) (lf 368669)) (lf 1859787) (lf 3375485)) (node (node (lf 7895918115861830975622) (lf 1044959917515800588) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6107537483) (lf 811091) (lf 810743599364210734)) (node (node (lf 12013854883) (lf 16845881520) (lf 12013854883) (lf 12013854883)) (lf 5839167571) (lf 1153056760913395896) (lf 139647037456480)) (node (node (lf 97318524477583) (lf 990876589812301836) (lf 97318524477583) (lf 97318524477583)) (lf 138553297895628) (lf 3326241) (lf 1144013269854748700))))))
set_option maxRecDepth 524288 in
private def p17931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ca2edc5db0eed18ce29a84530861176e0b686d083fb1bf40fe8633117a00cc01b84830666176c3a9463383fa00cc01b86fd089a1bb4241848d0a4e259c1998033006e164431985db0ea918ce01980370bb62c943a845ff87c20f222f4c66f0cb9176e4ea89b9062a24022e7c6770b9e013a283c63702e618642ff436d96b2013a0fec1fd0f0a1bf422c847912ce13c4341844d0e1e0db220ac65b0cf21a121b6c9d50a0e143c061857f13c20b84088841706da18d431986770cf619142ed83dd07b60eac20a82cb053a26e41cb8934882b0eac2c8848308f2271c01f83ad128e27b4089806d0196031c480891706ba01c420a8141014d07f6283850f0f0a1bf422c847912ce13c4341844d0672275406181fd0afe27841708111082e2674166898d138e031c01f806d022624d44a3897b0bd126764ea89e105c20ce428c850f07560f6c32286770c6a0dbc4ce898d079e031c089806c933b0c4c1648afd004226e418a8adf120107f60fe83e500da031c4c683b713d907f619c859116c9067e0fe819e8bd303541d683db01ee190433d85e892f716442c98141082a0a5c4d2475796861942341c47909060104023835d133a15e44bd898d0ead19ce34186730a0526364ea89c70676245a3abc5190086011c28783cf0eae27841d689c692f7010c4a349678dfa22f6273898c8e7f05cc39f85ec8bcb19f42f2488d8e421732441c0d501ed175657c85d490e7092c348860d8cf21832434c52f0ceb19e433a85028f170f742ef87478cee19122fcc5f90e8719ec2ed473f8cee17f2390c67d0ba91c3e2bc899c8dfb1bb43c285170a1e11e428384ed09d615f45b381bd019e1c3c390806d15d6011c22086fd0f151c3e3878721806a00dc4f88967085226e2387c0cf0a0e143c2be81bd16ce01b457584790a2e143c22080470b261bf413887428dfb27c44bd8437138d1bb63c285170a1e11e428388830e7e114c27684eb086215f421981bd019e00dc03686fd0b260a0413e82710dda063438746fd8b261d1c136826b0dfa0634390473f8f0a11e44ce873f037a116427647858a1e11e4283845709d60bd42bd473f931a220c2c98785050209c4434873f0e7a2d5a3c2c8830b2622f43c1878500da086413688729107164c5b3899d08a6094444188bd04d62232441c25108a609f4138888296cf143c283857b022e15f25b2c40b13d91dc63b8876f00d92d8e1ee85d1809e17443234b618222105c5afc04f06de2d665ac85ce96bb0b84088841707ba0dbc5adc64516b319dc31a4b57843201b25aac04104192d4e064806c96a3045c036412d87c20fea095c12d003a04aa5a7cabd0a52117c2cb4b4d845e08b45894b218b2213245904b4b8b22156426085b496931634326463d8cf218f2318c6590c612d1e08b81bd019e01b230bc61b0c2d2d163078b438cde19825a0c2c5087d2cfe1c183ec967b164c2cd850d04c12c0e20e8b0288730ae421c468b8b921a2a59dc13b14792ce61b8835c8be719ec2f94b378ba2013a59ac49d09d519a6334846a966712ec2d94b318ab616ca340c5870a92169a2e1c5c30d012c1e2c582ff09262c1a587c1d10911192e346864a8d17162c1f883ef08c62c3a2d4c5890b51195e25985a88c9b152c2d345c98b0e1a2c34785c90b8619fc3268b308b8b171432b4b3187e20fbc22f84f90b2d2cbe06d8128965b036c08243b187aa0ec22dbc38b071a00a21e8c593051e16da1e5c3d10a260f2a595c4b50b552ca625e8488964f0c3c1868028964b16242cb86070b4b16242a384ad0b4910f620e843c96470c1c5844b21851a16d258fc1b5035e10ca58ec421084a067a329c5c50ca52c6e2498b198b122c5c2cb867f0b92192c3458ac8962f0c04259858909ee13e42d18ad507d92c56341864c96270c2c18480289623168c56acad50c990a8e04382a301c600a232fc65f0d212c3e27e85a2961b108c2128028961715242d1462d8cde18b2584c4ab15dd2c1e34785c30c9a1a2c2e4867f0b2e13e41f64aff815a074414582088c0f2bfc34545c78b8e181a32fc6790cbd2c160e281f696070ae421e462b86fe0eba2d1c5890b450c661f683190c961a343154b018c962bfe346867e8c0b19bc30245d18cda174257ec29d0591091e01a81af02ee064a11ec23d0a1a091a57dc045036207f40ce4af98cfa17ea1dcc22704c10ece1d983b90a452bde0bb819095eb14e41204af3808e0a7c18382c695e3107c21182b0956b2ad457882cd05960d1c14e832e95e30b9c174832e956b0d3455a4aef8b26072c2444aed89860c1c2444aeb808a06cc0364ae987860f042914ae784a62b9629c824495c7026404d84ab03d5026601980988c0319f43004ae1835e01140bb81a08003002c0028001009e0aec2e586238cf6188a56fc0cb01352b762c784a10a76166a2d5c5890a9616aa56dc2f700d92b6603083ea95af0dfc1ea83ae86c7132c1b14ad58b861a3a569c2c300512b0e20d852f09222b0a568c22704892b3e1ea8418959b107c2184acb8bda19dc2ef4ac98b1212cc18085a309fa0fb2563c2f10af52b1620f82af0869184e3418612958706142174ac186ce106255fc5890c9619342e485c30cfe1a3c2cb845b0b45199e235868f0d06199a55ec58b07020fb255dc29d05ce14d429b82b295731a343454ab78a7a167a55ac29f059d) (ReplayFast.packedGroup 6 0x10325c5c1b303452e2603282b094af089c1204a2794ae051c5134b878a522ccc580867888bf117c2cb4b85899612221cdc37f07352e0e0e5826086db089c291436b86da0daa5c0c6530d2a169a5bfc5c30b2d2df624685270b2d2dee0e583b896f307540eb85b696ef01ec04c4b6f87022dba5bac2c506b12cb62258b2c957f2afc1f6845f08c62dce2cb86070b452dbe2948671157e0fb43478b6e96e32ae41f68b6f88c6168a5b6c65307dd2dae31b868888a31564228857b0982156417582f9087d2da6344859696cf2c541f646198a522cca22ac0f70c32013a218c45508612d960e8820c968312845a04b5d80fe02ba5acc0db16af044c07e420b837a094a104c2090416073c0d04b4f83a20982596c4a31659220e2478882968b1a3c58a86788ce32c542e18670968314ec5664b3f80fe02c22d9c5530b652cce24985969663128c2a08b2d855e2b32592c49315f22c865808596963f032405a4b1d894e166a57fc4c715d52bf625383f50b312be61c18af785fe0fb2571c3f505652ad6299857c93ab0c041f649a585fe0fc2480c48d1649220e15382a88f0b154c376c4c70b651a3631e83ae8c43070c310435b88f60d6a33ec29d059519e617f8abc8cef00ac37643198b160c62107c04113a907b610781ec8ce3161c5a7466f80662b8a218c41f086119b60618b5c8873153421c466b808e2ad2334c31b1349197601d88828cb3164432e419f808a067a326c5890f0919262ab89008c7f162c59f46278226094a215c5890c990aa620d842a81d300b40744187805e061a07bc0310551023e015808e812300ac04840938056024a07ac03b01ed03b601d80f4814b00b4076403980720292053c039014d066e01e819a81df00b407740eb805a03aa15ec03f05790aee01f82ba857f00fc15f45a78b12169a281c68d0a05004633680108c3f19b430f45d98cda17622f0c66d0bc1186e33686268bdb19dc2f646118c36184231cc6590c7d18de32c86388c4319bc33446098cf2182230cc6190c4118a630c86488c3b186431b45d38c3218a22e6c67d0c39140e338850288d719ac235404f8ba6013a2e5c5cd009d17062e5804e8023170400846578b12195a12cc58d04b1165e2c3859687e3162c1f843ed8b160fb21f7c58b07dd0fce2c583f2885b106c216442f883610ba14fc047053d176e2c885da8cf7108433d472586e21c9236fc49d0dbd07f62c781fc95e316445994aeb8b222cc255bc58f156d2b7e20f8b1e958f011c57e4abb89962bfa536c043165929ae2598b0a8773164c1dc4a69835e2bda0cec0450339068602281a0834b01140d242cb808e0b2a167c047059d0b2602382c8858f011c16342cd808e0b322dac5910b6916ce2c885b2834701140d14191806a0642134c59304d116762c7859c813b00cc04e409b8066026a0c0c425030102ce02080b28887108422140ff808603fa080c0430201041602181048207010c08140b5808202d2057c041015d02c602080b0813f00cc04f40fd808603f2219c41f086511062108440887f108421f418f806a063a0c9c03503250ac601b82b0856b00dc15a42b3806e0aca130c59304c1098e2c9826284cb164c13242678b26099a21ac41f0869167e2c7859e8b37163c2cd45998b1e16621a2c041068918ce24c86328ea7127c3a94a05808a2c724f8c03715e1278601b8aba93ab02bc040808381061222150c2cb08460a8429149c78902075c0ea852313730e3c1c880288113120423f8089161926961a1837a868b03241a289a483db071c06480cd040e2b840f6429f853e0b224d2c0830161267629a84530af526362ab84bd084211345a0497792ee011c1e5433f85fa0d9c19f48d18a8e152446844318a6a2b1c218497b8aae14dc1f0857e92ef155c1e583cd05420b222c2c389074d160e2c185050b09251e5028139147924d608a81130afd24061f283ce8e8315ec2be811704a50e7e29b839f0a451c9625e830706bd1c2e00c801b02511bfe37f816902d6211237fc85b02da1eba36fc4bd06e213c236ec4bd06ea13c2365c4bd08ae0dcc275443b883a12c42a7819908751a0e21089008bb7154c341405180a21d4c2ed86cb0db70a0413886ea8d971b8c02885db03a21b2a330c553164101462ed8051128d196e1808abc80a319842888421006e18cc0fe86e30cb624d4341828f00a21b6a365c033006a0a044b386dc80a3108432d8935051e014402e8b1d08421b7c4bc81990d951b760f886e68cc3176c0fe86e30dba19842d08051002e01740ce8295120229ac37f82710e011bfe138874103321c92330c6dd006e18cc028801700ba0674480865b80a2017400b819d0cb6259c37f465b8cb6259c38e465b896a151c2d286930cde19844b387190e16066432d4967806a245a36ec6dd128f0a0c13886ae8e9309c43a446dd926a154c3418035122e0a3c36e81690d4924d601a8723122f14e456846e384fa176a36dc69f02d21b6a365c6cb02d21b8a36fc6ab02d21b7a480c44d0aaa19ea45ec19503ed223622684b909d91e161c183ee8c5f19bc31743b5876a148a118c2310a451d565a287508ea700cc01a8211038e07b23a8c21f04911c3e23e84f08dfb06a44bb46ed809e22340494683897616d233dc4b9088119762038b328cb7106c01a803714d210ec2148a6c8c8b070c0fb4633883e)) (q (ReplayFast.packedGroup 6 0xaec07b85cd0c490d56148819c869f100c57f4203869e0d5424441fb83f6080c2444bb9829e2ee263cc3ad01e92b660328ad898ef0e241f08537074d000e30d8b3700060aea040c08103f602ca56dc0cf15b531d603a803893e704ec09a89f298e707ac0f880cb013531c6240841f084a259404d80630196064c0f54c6f875a25125fbc0bf17ed31b603f8b0c98d70eb45eec0bb17b931a64a88417129d30660298c1892cb12044b2495b92b608d44904c678176243262ac4a90a1216fc2cd496583e22f7c0f746fd98aa26d416d89d0835b06b437e8964830f08d40c34c65822204344954c63966e179c0754c61818a317e03b80ae98bb00d401981f098b702fc62cc073011d2f7e20f842517bd2b8e57182b098af0c9c04d41ad835a06ac4ab4c5585c60b7c4d64c53827604d448c4c51817e030c47b4c4f8b9e172c2eb8be58bca2f92626c02d00622492623c13b188d014e00c80530135312e4e8841713b9312603b80b2988f04f44714969931206ac4b443b785d60eda4ecc9cd082e2762622c92b082e24a22eac0bf00e61752621c133017e01cc0a185d5811e17540b94c29883e10946144c418a2214742108423079e0f341a382c8987f272c20b89d68377107c21281bb032530f64db839713bd30ee1c183ee9873086427849f1883e108c1598afd13e11d5620f842307420aca1dbc42108460edc16546a98a9e10ec0cc87548d4b1a94354806c8d3f1a7c350806c93a7277c20b89d2986f0c8c17782b0986b085c0e084ec9867055409548fb91f604e44964c3192b610a44c74c2b88ae13aa614c1b9032530961088294928727044ec83ad1285308e10884ec984307041294c1980f22c3260bc30107e12e562a18b94981f17441eb4acd894a2b32603c29d05652ebe0d981a0972f05dc0c74afd8a7a2bf25bfc0cb01311f8e11681d504c11ece21a81bb159913d606580cf066513862b1856f0a45135e27084d70911122e3d987e709ea122c60b87da89eb122c27a87da8f9f0e0c1f947b3983212ec60a855307a1122e24587cf1836308a245cc070fce306c3f28b7f0fb2122c33f864b157216943f1898d181e1f5a245c18d175e2ffc3f0848b08a61eca5bfc557044e301c3f38c1b0fca06342c98c290a5e1f8c20f85a50fc21a3c2468b7e8f6706345ff8baf092a1f845cb87b2980f30642de8c069837126c2df8bbc983330842c98c1b0fb6306411385390d421a7c2ab8c2a98331f3c6128c310f660a1460c4c098d06223461781b1181130c66128c230a8b14cc2a24c2f897211342754c2b974a30ac5cf4c25980a3084612822705021ecc0e583b9185b099c615c155053130a6210855d0a5d309e1d3832b074930963e785bf184709f43f24c2198361f6c2038c15982a1e5a60fc49b0a7d14be1c4852e983730543cb8c1b0fce307614785db8b7a176a60dc4f5182f305c60cc7e509362ef260bc18d0fba2afe2a48383157d13d62a4818d0fba0e0c55f8c0489e70e0c609443989ea11b4279441d883a10e260ac16b0fbd304e2cb8b0113a930460898102867b0bf419e4ab787ea2ada576c42115d9303e32d87dc958b15045624c0d836e086a605c1cb05320982604c0cf0435301e25d8aea8a4b03c412544338b72166a0c6c18d0fca14942df849b0b35063629285270a561f843e7849908a610cc0c682810f6530162df87e498070abc319423f8a2a08fa600c5130b012e562528b94974b164c5d24bff8a52165a308c43b0332198c308824c81bf040406ec0df01ba148a5f7c077018a026404d8ad3015e0c1c2658bee8bc70034004833b014e0aec2e985e297fb0e5c052c0d501490cde236847b06650cc619b847306610cb619683210911141e061850706d1176611681d504cd066e21b819a81df030c2fe863502e60da40a0833915a5001605f802b021a03bc2f385d9166e00140484bfb817e00ac01d80d50b9617945fa4bf98046007c0974bf78272024a26dc4db099e12225fac13901d52fce06b813101d50d862e985f086b70d6c1b04ab1882e2ac25f8c2ed05992fbe2558ba886530b642e7431d863a0ca42444bed87d614dc2aa852297d703842914be981aa03aa0bdc17b03252f9e0d7819c97cb03a4004808e97c714d42194be180f2026a2eec7210bb92b4e03b80c5016103ee4dc8bd1079203ec5694bdf836e064a5eec14702122f5c06c85df0bda03d25edc45b0b452f6606c80ec97af01d40534bd585c227425e9c9bd12e610dc4ee4a7994f6105c53c4bd193720f3233ec2e70cf9061e0ba8186979f078c0c84bcd84d609e413d87b897970804063821a9793072c2a2850d04cd2f1e0748bc58bca17aa5e1c4b50b452f061a683ce8727038c1c9802102512efe4e38260977b14cc2cd4bbb8a92169a5dcc0db01fd2ede27e846307d92ed634a86890b52169c22d8bb389ee165a5d8c2930b691516254859a8a5f151429142c589861574162843e885b0614297842c88d311a412c4baf891a165a5d6c4b50b5114fe29f859a9757071c0f74ba9838e12225d3c18d04892e9611389c707712e8e59384889743165c303c6070b4d2e7e4e3826696eb0c1c2618b74973b150c5664b9b88ce0fb25ccc22704cd2e5e2a18b95831a10ca5c9c19903ed2e461138262971f17242d34621896e1882281c1d704c90ec6281867e86ff0dfc1d84b8d860e) (ReplayFast.packedGroup 6 0x33b62c98cec99a709c466945e385aa178a21ec5470879335e24e8cd68953163c25448838a5a220a216c49108590a76023829c89432c5431f4435894210d21b1c0ad06c50c5e1b383169a2309bc1388850882b10542cb4d0f8422329a309c26f04d61ff2234c613162a11a2686c21109dd308e24f84bf1845342e25e835c9a1302b40af433d86ce0cf25d1c4bd174511a623483f2969308842c6838116912dce2c78b728d2f0a540b2416782ce2f6a1d4c2a50751185e0e384bf0422081230ac6170d2e185432983830b46118c1f94d07897e081a5edc4b30b4515760e38206887f320410342c1889e157425c82c1087d11761c0845c96e7132c2544461893e13b222ecbdb08ba11845b9488188f6081a433c867050a22021d8c41b07622df2682c0430082057a61ac1b9194230d25a4cb4917361a44230867497b7161c33986750d1e1a145ed4d03896a19363268ad516153316042812e9737162c2d1869117361a3a65fc371197d1a36346869097b72f6c2cb443d895a10f222fcb150b86117c6624b219642196a680ccf519ff205467ec271108933ee2ad852299f3207c15388408b33126c2dd85989727070c5c94cf3806a09125a2cb450b4d2c46679886f05061f1233ccb110cf133de329867899eb0a0c13788ba99cb3394444827b108933ce140827f108933c60cc843c973719d458a8b9a99df12f41b884ee99b70dc466d8ba682cf2b544ea416382ce058c03f80b299db12fc5874bed897e2fb2675c2ed079533a61e683cb071e0b220e7c3cd0796146428e8391071e011c0e74ce7948e04e45074ce58506338e13e87f687a3156c20383d0839f073c2444ba7893a0dc45d34cd786e20c1c19940ed81aa041c0764ba9810a335a5a7c28d169d12a62548c55175110d601b80350869338625f829899bf146428e8c9699bb09f414187fe99b72bfc1ae4c4f8182313a600c535031d2f1e2858c0084cb074414582648bf3143428a8580888701140238442846317e40b940ed978e03b20e9c025004e08c20e7c1d3039e00a220ecb430839336603c812e99af038c09741818452060266ac26f107906060e4818099a709bc13687ca974f0c1c19a45438a862e9a33dc55d0cf533460de821a999f072c5cc4ccd86020fca639c07d013507c6639807903e10ffe1ca83fe9997032c04f4cc988da11ec197485f999209fc13d885e8883112c2aa8440996b0a2c65a4cc98ffe09e43e64cc7819a326a662c38107e5330e1988335006e2c4a3d9c58b070219ca0c7c4350f66063a660c211157532fe24e84bd060e1c941ac8aff180e0cca65ec1d1051609a25b3cb0b07062d9c3474cbb80f2027265cc22715a206440dc8240996f127c278460f838a08840cc824903ee1814307423f8a0a08fa65ac1d10771119623285a2830306240c04cb38046176245ec8bd0d052fb60e3849f0911008e00f802302512cf625481cb16792efe2108bec81f7101407d4b9f8b262e7a4f0c593177d11561698454800700fc0014005827200124e3c593138d0a8602382a086330bfc18c439b8a520e6a0a4c14913c11cfe06c873e8077036401d45d582661752638c46f18e1178e05e85e297f704245fd46118a9e184203ac0bd00e931f605e8c7c98f3042c63c41878352061a621c109188530660198c18986b127c61a4bf5821a2fd25fec10b17f9066e0d5819a963f0d2c58f496588de259220ec4af08392f3e0db8bce965b14d4596465d820e197232cc55b0cb1067e0d8819e8fa7122c3e94aff80ee2bfa603c2e7180d31260628c488eab0bc43aa4ab7894e2ada0fec47103f92b1e1738ac694d300d45344c9d8456327256ec5bb15b92eae1088baa8b6b154c2da4cb188a62e52657c5bf0a8932b622984ea96a306f45a8460b8ce6182c1244cab819a027a5cec2e9068e0b3258fc159163d020e0c78b9d0321020606380b30102020a59fc0c90696054c59f4ca988e60d7a653c49f09dd32960658c9a994703341938be0994311b423e81ea95b706fc56d4085810e02142444c9f810e0c4264ec22900510dee067837a97cf05dc5f34c97897a0c1c24e84888b6b16f4578436d8b260db2264c4c9052216d20fdc1fb018e083a18bc2fd062d2fae21184210a3a14441e48bd785d20b224f0cbd701b2325a343cbeb065d0a7658689e1053a148c1168028885f1a1c2f4842e8567108c20f82b2993701e404c4beb895602641984be9897213ba261c10717d10b1e16384c30595038e0718bea993301c464c4ac589462b1264cc0b90121316e0f084888be70c7404d45c185d601b203ac07518f900ee09980730056030c0848143007617042e585f30e42048c1368c5a966f2cdc32383da98af155421f41f3819a315a0f4c1e908ea07ca1b0c3610579325e56580ec992b0bcc1594c9385da0b2a566c18f159a064a648c32b0135323e0398090991b0b5415d473f8212050c39f80f4991701c405c80a69913114c24c84ec990f037407f4c8585d60b1a641c0db0201320603b80c5013531fe03c866e865300fc194423b802a006c0364013802600640364239847608e42914be58e422f9222ac03f05361152261c4c308812fce0868bf280fb01ec03e8488972f06bc5cb4c7d8676029a5ebc14917ad318e0168c6298f7205c3fc827510912d760a88b5c9873127c61c4aff818a02622e6c2d30536))) (q (q (ReplayFast.packedGroup 6 0x81428e850917a610bc15685d10a7e1d761778739874a0aca2e8c2d7007e10541028183035a004c20f84230ba20ad41898111082e030c3bd8b5e8ba30b5c01f85d0855b0b5c01f8415040a060c0d680130e0e14fc15683f70ba30e54088841701860f743bd85d0855b08140098707082a14fc39c82ad07f51ce620f842305660ac41ca83130cd91c1e20f8423186d14fe4e8843712e110be20a8205030606b4009841f0846270c4b7895f05ca00f4017842f05660ad41778313137626fc19588f501822d82217c3950026147420f84230a1210bc15883130e0e19b44dd442f80260ab41fe89be8477004c20a82050a22147420f84210846015c02180470f0e1e3c158848d0a4e062c2bb83cf0ea21da43ae84f30ee9062e3c689ee830706e4212841f03223154614818300260a9420a820508ee11bc2108251047610bc3c988df1146062c17784ef042221ec0cc896b0a7e25d2217c48d0a4e10bc5be423b884a107c0dc819118aa08ea16fc2df05ca26ba20ac421084a2eba18ac9ab0852257a009c2050a221424009857b0b7e004c39c851d0a3e107c28483a7062a091420a88230e12257449282351a351c2621487089047237413e888e8e13258c1cb891a882b233413e8886862b14740098509074e16fc39c820508fe107c2378421084a2b8461481b90466064438484e9179e084437e8333082a232c44b88751182066418a8970882b11fc2378333082a20b443b8925054e208c14188c290ef0764626813f104625b44d789ad007a06ac0878c4e9047147428483a7083e208a416c8f311f20e5c47147098b7e109420f81b9032230a41288035040a11dc240851f08de13bc0f780cd0e1222fc036826700f2333220ac41f0477105446e4013840a11dc237857700260bd42754013822e1ce4102847708de108421284230a1215dc27584ed0b3606f406781a10476004c02880290b821e3c3c6c979086e271239cc20513de15dc39c477f8e6e32f239cc205136a277439c8205126204ec1cb882c831711bc2408c5d08ee01b410c8ca7031607aa39cc51d0a120e9a384c7090f251cde092812716191c2614186d88d53247c4c2431592da0c54475453f8902147c61682948827055413342058aea108421281c103421204237853f040a1df43bf8413154209440dd888b04f221c410881ea882711dc240846f042a081c06484f0840b14fc2ba8579084210940e081a108ee1204209820509ce274a209c53f0aea108421281c1034211dc24086a909ce081c209815d13d5104e29f848108ee108421281c103421aa427382070192115c2ba85790e1231044f5834b08251c26089823b16ad1aa62ba857913a514fe3548575088a14fc2bc851d0a120e9c2ba841f0af2274c17b851d08461424158870786460e92354c7370f1a1c2443a88790e0e23642ba857905321aa44d488768e6f23642ba8579113e1ce439b889705321aa44d4889c8f1b23642ba8579084210940e081a1088a0a6429f897903321e3c3c688cb0d52234c4d4c3d513bd1aa62ba857908de274c17b8c410226056c2738aa10dba2faa29fc46f08421aa429f88db0506211a46cc57513511aa644588d910f21aa444f4d318196004c04c4823909620b415388229a23107c2128bfe999b01941bb809a987b11dc23784ef0aea13c2499cc3d126532a647f894518862552636c05d00b2086a30cc2a5074d0efe30c88d8831700d4240846f03de062c066806c864b0c9415842cb8842108c1df82ca92af255c214896c882b107c141884a85531054154491f923e0e5c4c04c5785e20aca5ffc1b703212e9619c80b496a7036c6364b3988ea11f42764a378a7233cc5d2476f85ea2d4a21ec5a50cbe10f23afc46d19510a2601a86f50ede1d7c38b818501ce16fc51b4285850a0a243524b0387c215ea550c45708b201b23abcaa915420cec51644f9962a170c57b84f916651d4625e804700820c1c59c45598d1e170c5be44c1898215642214663889a315a30ac54b0ea1182e04d809f093e01f22e0c0470b81171e25b819908d6198c2e38b0488d30c0431f875708d5119610f85310c1509661c1861508d209643478464895f0e0c666448f85d20b2a235c54d095d0bf620d848f05fa11aa257c4af1605150e1138542975701e40144b8197020fc245fcd11103a0a0c45f4b6b893e2eaa427c1df16fd0dee275837b09d918660b6884e87370a9c30c8b6b07352dc63258b7095ab196c56a8bda976b12345ff4abd957a194c5da4d2f893e32842784d2d84220a625a4c54b169134ae2a48b6e8ddb1024376441d883a19425b4c49d19d9125e1808496968f14d425d85530861267617582ca8d17155c2c044318932114c644899d086213ac5a3857c8b9317243458b8f0b52194c27b845b16d12976516814714b9125e2598b668633125c04683189a5310242a985b90dd91e1620487849a4f10242da48b98a66126c2cf41f983f222e2339c21f0a6219ca692c38907c20f32691c4070b6934861f8881995aa10aa0fcc16d103105f60d8817d03f2067201cc0710071347e08180fd0aae037268ec27b10a1346e66e88909a330c1c1b8832e9a2f027465d81d704cd17de26a807c802300442fb81229a2b127465e851f169a33b259ac371097a2cd25c2c1d11709344e1c189d4887f12fc0e38211087e07ba61ac2171869) (ReplayFast.packedGroup 6 0x273449e81131772253c49480d78262035a0acc00f0e0e02c605b836b18a201dc648400382220f5c32086230006030c1b589bb13060afc087853e80070f5c32383ff000626ea044c00f01de1c1c20f842108462b1c173867d180e0ce415883ab072a0c4c195808918a202c2044c0ef001e107c21182e705620cac38389d9082e311404488f6816304441eb83ff0c5223dc494802b02721b14027408b8222003c0778707083e108421189d11896030c0458ac705ce19f4603833905620eac1ca831307fd022e00780ef0e0e27440618c4b02220b9420f8423138600fc0ac88ff0056022c2e5804f0b9e1c8430e85fd02e6050415482b3056a0194189809119320da40378913067202c2154c111001e03bc3838c4b02b223fc04589d101860b944e1803f0056173c2fe81730282172c2f282d1072a303c49883ab05e22fd408980d301fd05664e1803f001e03bc38389d10186312c08882e5083e108c1958931056a00b41ca8c0f0b960bc42f2813717e6255206bc0d718c5022e09c89308113003c20f84210cfa301c1e2839517f624f2039c139001e03bc38389d9017e022c2108c6900e626ec5638353011101ce06b80730056107c211803f0652318c2eb839505be0242077c51d0a12003c3ae800f08de03bc23f8335057903be00782a901de030c4e540ef87ba279c224841f001e147428483a5180e319415483dd05ca30fc28889d7125a26fc016803f01de254c09b83cf0596123a077c41f001e147428483a5180e26fc15489cb08920af41898c65085e0f741728c3f0a0e03bc1d589e3064a243c0ac8102864b051419240ef801e0aa461f83dd05ca319415e83130892272c20f851d0a120e9460389bf01de0f6c4eb40ef8c821d1c3a180ef00ea243a247c41f084220cc24788308a0f2504165873e89db254c098892c891f111c59b4449827624b2217c00f0a3a1424034873887ff0b841b48b5b07ad0f764eb841f0846003c17982b1062632541ca82a90cda272a03ac14500e90efe05f88ec807b00fc01e896e86d7030c63343258676141a178c9dd18de270a16fc31305690b665a8857c85a3144428485808597275c1d68940857b147420f84230a120ad415882f107490ab62d6841081131c1c01b847708fe147428f8421008e2b1c33e808906be0f1407242a9883e108c1778324848b273419d89c08477149c24682a8846b107c211807906562e2464841378086036c09b420587561032047c5dd011d07fe07a85f10c520f6a0d4c3270801066e1938caa801f003c49241878842108c247400f801e263a09bc425084600cc5d5410f836207fc50240eb83321a82007c00f1301035619c82ba818308045ae40a198aa1002007c00f09d226da007c9810182242c06a88f300e2003c300841512da028401e82cb135a1c84016810d047604e44ae8c990352173c2fe85df021e03ac4cf410f814e0d9c0b940eb82820dac0a2893b16b2252a06ac425083e2f3c4ae81bd082a25b400786010bca147c2848245046a061c0ec8b7f00f2252c06b813701d2041c313893a8183003c300841512da02842f280410182257408680d5006601dc58680d3046a04ec07440d5882a25b40078601014204342f2872108fe11bc4798333027203540ec8c55011e00244d883ff01d503560de8bcb133d030602081bd001e1c8420f8425006a30a40c88bcf04660764479813f17ca3164083894b16a624ea050c9ad083e109405e80c11302242c4798bcf055a25740ec8186801f1054016896d007a043c49d810705be08142e5800f018626b2007c00f12da043c49d810705be00b401e82050b96035416881f5016e17ac31282f505d20bdc4d789ab136a31e41d684370282028415f8ba51215003e4b6810f1276041c16f802d007a08142e580c3135a043c102893b12da180c31282d105ea0ba417b89af135626d41d6819b086e003c15e42d1821e24ec2f580d50a22147c28b84210a120b644d78c41054226ac1688c7885b325b4087893b05be17ac10286650a22147c28b84210a1215e44da82d907560a844d5843708910b6632e82d1933e0dac4c042058842108c16882cb040a15e44da82d913560b241a389b2840b0b44288851f0a2e108428489af05ae310410242cb935a0b8437e8579135d043e4c089b712da00f40168575059626d42bb81ab135e043c2e580c309d226b216fc1ab05be26d21b5c1471216031c1008b5d0286252a16fc575136d0b2e16584e513690b2e16882df05b20b2c4d542418a3e14241208bde855b01dc5bf423b9a22076409e808e840b0a844d54185817624220c1c183008a11dc240828b16aa060e28f877e800b00140c18c5510bd060e66e8d1d11210016002851f0a120902017c36916b60f72009c06900d6094a002c005002608142888509005e001400985bf13e100be17885bf0af5001600288db02da2142002c20508ee11bc002802f0aee13aa017c41f0846004c00282f1056208ec01b820508ee11bc1bc8b510aee13b2002c415040a060c0d68013083e108421182ad05ce2b1c60382b106720e54189837105ca00bc1b5832b0cda25844b888f7125200f405f81390222001442581850ced0dae28e8509074900be20f842305620c4c4b18973139200bc01e80c318ca0daa172c3bf05ca0b8c4e443bf97aa2772156c2ad08420efa156c013082a)) (q (ReplayFast.packedGroup 6 0x1d6c08d811f023a1d14372828b1a1103be2938b3281d303bc136827901d1043e057867f1572043c215872a82af10ac057410f82ae043a0acc5bf07f9055e057854b0c0d043e01b8c770cfe2ae432580af00661cb4535872919ae1c9c57c872e81ff1a0c37c40ef8ea61bc2074c71512ce1cea06ac2870d3903063a986f6817f0bfc5b340bb883621a205bc2710c2502c61f783f107060bfc3a540af815e02c405b816d02d21b82058c0b1016f0a442ed40b18d8605ac34c40af8efa05b436b4093857218aa048c53b0869022e0228041090e11ec1064089824a08bc65e407596de204a039c1df16ed01be2a58800809f14e43f58533009b09f440d404b84c204ba006c5110a3a00341e7403f80020a94618400d85d23102001c00d017e0134472804b18a202ec4708003021e23ac27388ff007e23d421b807311ce050c02780010536010405b88e300de0eb447c82f516a223ba039cb3f11f901be1b0865c809f000420f8421006a1e0421488e8809b02fc00680030176238462888f104022c7c47e400f806601dc586851d0a3e0392006c0c3001a2684001800d06d601040198077161a02dc28e851f0402003c5ae80e4809313a42bd400d800602ec00684e9122900fe1a4802a807b00041528315086e255a015c42108462f5a007c157040202ba006c07703e6000c05b800d016608044d1400d8696278a001c0c3030a0efc4c1807703e6261a000c00f00021d544c9857713d10006007841f084603bc383800105e63254158839506260cac001800d0cda24ac09c88f88007003c077870700020bcc20f800309ca274c2118ae3088a00aa001c00f01de1c1c61e8003132100ae420823b1089000e00780ef0e0e0004179841f08460ac41958c9506260e54001866d001b23dc09c89288007003c07787070002111420f800d0476000c420400d8846107c00780ef00020bcc5718707108a000e20b898280030b44000800313ba06ac20a897280070004168800d0002000c0d582d1001e03bc383803d12e2105c015403d882a0b42015c02b009a01240d3841f084a24744b488eb035a24e409c8c29032208cc0ec8be5188617ec4a48173028e241c016896a8057013402481a7083e109420a891d11d606b46148191046607644b4813917ca17ec0b9841512d60504240851f084210940cf8b5904ce252414981450402241a001c001009a01240d382d1001e03bc38382e50902107c2378425189624c40018c29032208cc0ec813b005623fc0f78be50bf6190c0b98141134e00f460883ab07b500f64a28ca9028e244c016c0c7018100ae1688001001b000c20f8425179e002620a8968800710540d64001800200344de82d1005e003c07787071392030c4ee82e5083e108c632892b005a0ca42e585d70bca00241ca82b506260cac00188f8801300044958c6505a20034017800f01de1c1c4e480c305ca035c4a88009046a23e2004c001001e03bc38382e518ca24ac4e480c305a20034017802d0b9617944ee89bd065217f4004813917f62fd40b9893f01a605045ab400d8012003c07787070002272406182e5083e10842118ac705ce0ce4158831306563194495836911f200ac09c86350d8a173a004c001001e03bc38382e5083e10844ec803d11f2002433e8c07078a0e5449f8bfb18890026168803d0056000447c800f01de1c1c4e480c305ca00bc4de800d0626002401f82b28013003c0778707072a319462285cb02721c84048800918c500fe00780ef0e0e0b94000803d11f20b44015802f137a003418989c90186107c212806b18ca31142e581390e42024c0ec819103b6258a006c00f01de1c1c4ec89c90186107c21182b505620e540348c65188a172c027813917f6035c39085d318c624fc6348009001a2ee404883ab06ce323201ec00f01de1c1c00089c901860b44172841f08460cac6328c45056a0ac41ca806505ce00bc06b8be118d1000600780ef0e0e02c4000841705a2003c077870705ca0224017808b0222107c211803d005a172c02787210bca174c314806f056a0e5401f83d880df003c07787070112105c4dd89d9022200dc288851d06260cac47b813900e6024464c8009001624345fa804116a6054c1ea83cf01aa103201ec001001e03bc3838c4480030b4400780ef0e0e0b94044841f0846000418982b5007a01bc0178111072a00ac5b1406f81de003c38382e505a20224211841f00020c4c15a8395007a03a4158806900ca00bc08882351902026c00e806f00ea00b406b85cf181e253448285df07560eb463e8937028203fa03ac111124e2464481878b00e903a60178111001e1c1c01f8929005a303a01ec00f0e0e0dac6408c508003003c0778707016203bc007870705ca0b440448001005e044401e80e90056013c30e870706de24a2074c00f0e0e0cac494892706763204481403d81de003c38382e505a202240178111083e108c01685cb009e1c842f2861d000600f419582b5072a2d8a01ec00f0e0e0dbc47b400382722fdc048800904f203a2000c02f0222003c3838037083e108c001839505660ad402b832b18a200ac2e5804f0e4218741b489bb11ee00f4494894f0272024464c8001121a0eb45a9893c807b04cc647402b805a00ac471402f882a00f2001c111001e1c1c0018159005e00fe1d58111001e1c1c4dd803f075a) (q (ReplayFast.packedGroup 6 0x33ac2bd42498a960922225ca4b028e286a035c06b00ce0faa221c1210b9110fe1148190886f16b42da443590da05b43e343a38a460e8c152800088632b940dc8af484c70184129422f845e0494131442f896233c220ac13d13e906ce0ce81b3036a15f21ffcadf03390fc617f8d20868f0d1c20541ff80fa17ca085c10b03fd0fbe13385d90a3e08bc19443dd96da02c21ebccf7016108c605885a70b52194c5db4039817208c401c43c7836e03f21e2c54b0162194c2c4838107da118c23385a30ce61a3a1dfc555089614d42be43b18a6611344468c2f08862ad42bd82f5022e00d2058cc1b0d2a1a241df80b1078a195c2d385a909ee116c2cb83b0878b1a545dd43bf8d2a10ac34a85a90d2a1a2422d83bf1766169a1dfc6950b4a22821d8c89b131a22521d4cc1b07f50db65658c8a86d706e412943698aa6132200ac0150edd060e00a818286cf005439b4361802a2a821abc0150b810d4e00a8b468693005468a4329802a2e8a0e7c015039d0c9600a8c9c863300545a8429d802a0a7218ac01515b50bce00a8b7881f7005407d42f1802a2e7a173c01517a10b9600a89e085bf00544dc42d9802a271a151c01505450b2e00a8b26857f005458942bd802a16da014c015005101b600a806c8577164c09542b98932064214dc19905350ad625d8ce0856714741d480008563164467d42a9802a146c117822d03962e8a14dc46b0cbe29aa081c10317cd0a263848000850f089c51b42598a920962142c5291641090e24f843e837f149c0df41ab897a06aa11ac59317090836294845e807302e401c42018a72295a0fbc53906d907ce29c8cb8837f161c1d841ab860e336a0d3c03108a9067e0f18ca4814f0a0c0534193828a284a0b9c38902e506161c483e101a905f6236847306b905ce023804307c2155c1e74157966a1b7c1b8849d060e12f421184210002324c152835d19ae13d462f811d84222bfa089cb350dbe06fc1b8849d097a0c1c5d3832f01960a940008b2319da086a081c015097e2b842aa844d18462e5c5348539086103fe1ab8351091103f629c824281bb044c07e8103078e037200bc49d01761a0c21081fd111a30bc00b817d15e6135a053c27d05021ed2005c5e10c36029c00582ba81eb0e242ab85fe81d302b4265828b16c9039e2b1856f01c5035629b83a481830e3409440af8aae14dc581405f802a146c5a68b0e804b0084012812e80bb05345ac4059821603d2028c1e903de05e40c94037802a01b45a881bf0af900d600a80cf15b60b62019c49908a62f8a00bc49d09720ddc22784ea802b00d400a80170e0209c40194017802e00d402c86eb00a200da00bc03700a2016401b8035002a005c02e85db0b6a06743748293080e102407f86f30b8e1bba02cc281006500de0198035006e1d2201ac96700b100ce02c8539006a2b4460d874500be00cc01a826d03d21bea02fc05f183600dc3c88051893e014202fc01518d9014660d85bd00a1016e243833280b3306c02c871f006e1c8c2de8051093e0a04373405998361b8a01bc03700b2016c0e184b500be2f0c349860503ee306c0ca86830f12066439a405f806e152c39a85470a96016c0ec8015093616fc604873280b700dc60d86fb093e317402d81cb0e89016e60d8059096a00dc00a801700ba067439a86830a96183c3c44059802a016c02c805d00be1a7c0b68702806f00dc05780c101aa1b9a060c0af00b6016402e805f050902be01b89670db500de01a80c10a722b44060849f015e14e42ca8035006e33cc11e852100a215dc1d382710e750306138849f18ba072c13e870c817712e433140af815e14a400a805d002e067401b86330d061cc44808732815f02bc05d827d0e2d02ee2a5852900b6016402e805f08ba087c14186a4815f09c44b382830d5d024610f80ba811b290420b8a42802b1d4c04680150122089c13f826d0d5d024600a853919e5023600a89670dd609bc34e4015802a02bc2c4808d083614b404887530dce1ba42a5821f0dea0e043d984650d1e06542d280fe812309e4140871f0a6616fc0ec808d084e00541ca80af00b60164019803700ba017c12980910e3a1694349868f0bd22c5435280c1088a220c3888cd70512196c38940c1802a0e5402d805f0afa160c2ab83ea812315542268740811b00dc04686330e310236060828103b20054057805b00b2017402f80910f06126c2c7808d0e9e1dc4073811d01d2194c34a85a50f022bb43ac8ad50a961cc2074c05b00be017402c8771002a00cc01b865b19ae1d62073c0af002a14c45a48730811b0a040488783002a16fc364803301ce02344fd40918122055a00ac05b00b200dc02e805f002a03a463b818502e602443b28771156e1d3c1c180af10322bda0c2c0370c661cc20b9c01501820a040abc0370c661e0a060c0370c66030208ec017006e11d40e88c010e79043e2aa844d0af5005608780e9002a02bc01b8c770e5a2df439a8ab70e4e1cbc35582ff07062d9c25687330ea6126c2df86e9185e0d9418c4015806e31dc05780150ec22df43bb8ab70e9a1dac17f838310320fb2058c6950855005602d8015006e31dc08081570d1e2c545be811d156e00dc63b817301621ac457c86ba816300dc63b80b1023600cc09989f282e705b435f411d8ee600dc63b8767162a0e0c68983ef0da2) (ReplayFast.packedGroup 6 0x28a450685d5027a00e441c88471a0620ba06ac52d039600ec06185930c820354170840e81ab127c2c981cb07de044c65982a30dfe291406a813b105220e45c3881e8227127c2c981cb07de07c4187830d05522e0c660812502a22f9c1658189156629f454384e909ca158c0098310807714b406181130bd6102c19c840f02de05b40b8803b09d20d1c1a58a75143e29ec53b815b02aa293c6358a5e80770b8419c825514f2332c272853104b6105c1718a091526056c0ae81550516295451285d914c61f4c0a48afb0076065c537425b89be0b8425e8593151a2a040ae8155051615bc2b181bd19a217641f7819d00ca121c12d86830a7d0b862c981cb093e0aa41f781551705044e32f8ab2818714b408986650626198c555811114fa13a455180c30cda0b841b78635148a1d1c1cc813b07b6211441c8abf108d199633281138226102c55946658cbe198e24e8593081612f464b8ba71646075c0d58b7f0cd61134309465f9556105c55184e914f9195e667815516f514d657c8653016114b632b852d1a0205b440d452d8cae095e66a865f117e0e0c2a4826f19a602dc29c816701620f74413865304ae32c431f8af91092118c4108b9b174e14a4296809510560aac19283a50a6a2b9232fc26f1069195e680810584e20a0413e8105115622dc432887f0a9232c44598527091a2e82082c271117e09f4140810510fa218c65888af16fa19fc55c842b1125041613e816d157e149c3f581050bb917ae557841715362a9c5598347081e102c54f815502b6057419c8a5b075a17aa323c27104de2112321c28304e2205213ac4d304e9190624f8b288c4b11cc23d84f0866f12f41b886250dbd06ce0d98337175118ae1bc80d08c530fec1fe83a119ad137626e8a33026627e226ec1390262280219ac4d3199109de19a84d3091109d626e848884e718a4139827504ee2172139c88904e621ba314c867117518960fd835c8b532af433884630d1e16a21e8c4bb07a1084e109821500d9188e4c681f88c3f085c10c806c8c3b0c6c278461b8dbe15cc309c49d19dd1846127806c8c1f010c0b04607891a10d2063c041018d17ae5158a5b17ba299a1b6ca2b153e2a9c19d836c88db11ec2368335066e0e841fd444b94b2051c51441b388e2120c199417f82fe06ca1ffc3ff08950aa628f82a8834b2e2c0d243b1824a17aa083c49b0761040e0228102814b041c05245d18ba217f201ac2f500690a762c9829c8c07101c57546018a961fa22ffc15f077605921b6ca0f148e28ac52d836d0cb917f623f847706bd17ee5698c6119022bfc1838b728be7010c0b0869a8be304ec09a8a30845329940988a44834b2f9c0d2822901f9123e507813314cd10de21b848f146916be09e813b13f516762d7859c8bd7049c11680288bbb334c3dc82811035003e020800f17dd123e09c8a02806f032c01b40e58a2a03920a2c145143a051c5264145828a050c50b40c7818e00da0c9c5dd091e064a2f3ca470262299a080c01d0201016e23a805a8bc3315c19745b7844e345a080c10102c1068657081a101f91326137828304fe21aa197c46f08fe0cba11ec23d15e910fe3f1822f099108f621f823c87d7164407185b71751015e02b805507d5079e57a823d0a3e079a2eec48f14910b1e0ce82c68baf09bc14188568ba704d409e89fe8ba30edc2734097812a025c34340c180f203022e4c1df03ca12222e0c46f090207ba2dbc28f0251026e343809a8b6302dc0fc4597827a04ec4fb42eb8b222ea2166c2eb0599079e0f38c5a81af043406b417b959a05ec2cb45ad828e28822cec25d0a45076e00081e911da26240ed89588567142415941d38592108c0e94311858e0d6c1884597884a148a0d8c045036201b2281c503079d119e02084668b0f06dc0de823c8a7f0a841ae453b898e1e145d8453583120af2298caa5082e2ab20bbc04502ed023e0478c8a82ef0c94014817715c9040608a81008a53127468c40f793da273c20b852913b5001e0868bf301ae179c003861f01ed14a62bb8996898719745e284c28a0f11bc23f83328a07053c1e444f783620672264c503005112961c083dc888304f44f9426d979a1fac13687b4886f04cc09889fa87ff05140a18a14877f0efc42a816d0f310efe0b581690fed08e6429816d0f290876066860a81e7089c07981bf9836206a079c227100203cc40e842b0d1e170c1408b7d0f720416658881681e7176c21b851515e2089c40a80f31022101c10e40f3844e08e440685db100208a411585150a1a0eac08281bf01e61e742648af10b62204c689828107fe1ee2082c10502b62bc20dfc227077e145426481be877f087440a4239844e205428a84410dda08760b5879c837f1f4c11388010aa2204c1c185950a42147c28a821d0a3606fc52d881707fa0fec5988ac5088a08e430883bf03f1110621b85da87ff1f4c40086510ca62d0c3448b7d102e12945ca83ff088a10ec22081f886a716f41a943b18aaa0ec2262c2bf1611017e28f805e8953131425443df87120f7c1d3401580820052273c47f08ee0d7226bca2f027227f2265ca3d026229820d0c17f0341123e0a18147143111ae2058a8e88cf031c0364465843e152c5cd445f8a6611762ce845b963a0fe220ac13b082910a65588aa883b7076c214843488ab155c692444f8aae))))) (q (q (q (ReplayFast.packedGroup 6 0x7260e482ed05860fea0d1c49d064e0cac04784ef097e12e4101832b1682091c0d18c7e85db184c24e832317d22b1a14ec29d05ce053c0c7867b0c2616fc13783fa85cf063c2df83fb07120f8429b8c2708810b862df82c988aa0fea14ec2c906460a740c742c9893a13bc0c7867b0c260a8c0e48ac70b7e0fec2368557058f0e241e742c387120e842ab85028547063c195829d8b7e080e63b83fa8393127419c833281cb0f2c02382e681570b0c055820303920392145c5050a160f3213dc331057e025a025c5210722012a129c0f904a503ee1de83b481cb0b7c07d80e5005102ce5ba84a9016509ce2a588730b55082e62486968367082c1b5866e805704941394025804a0b241748ac7036600ac1a34273824e0a720d5c27b0355068e03181a2809701e402541d385da074a137cc77158e03d2131c3cb12ee0f341768bc680e7032c039832c84b3018c1314051895601420e1c57701a906ae13782831109063e0b6803a812715340494183967a05545e4417f893a1d4425e859303962c8c1b383ee82fb126465640918aa202420b3c5370b01041e0e183010b16041c27e84ff0cce2f6a083c3010b1627540b3865109f61882080c4b11725027629c825b0afd01ae0358d2700d6307401d8825105e01ac40a8101108602742ed410180d612ec32385bb020d027614887df0b8e201a01dc06b183a02740358d2900d6027401d826f114e22c445685bb0976040408381f88203154c18083830b7214cc2bd83ed088a107204ec06b183a33d204cc4a3020101ae60d806a81170c14181801080d72c44045883902fa02644178847013a05fc044806a82ff14a4667417d811633fa04cc08b108a02643fb41058a2a15fa04cc52b0116211c04c882e8117022c1d18caf01160a0c46d409d80760ff4082408b983605f4045809d16220a8c5bd8657199e046c0a885a70e4a1a3c58a8283119e235425788c682fb306c04e808b00760ff4588810596f6333c145811b000a1d8c3b68d030e09022e60d8ce48113060c044828b16d21f8c04582be82030abc2a0818e813b306c67a406b896a1f7a02bc31b04e900ee60d8101007610242ed828f0522015c67a882f104a201c40a87df0b8e210a02bc5db052216f434180bb190a015c013806b06a9015e1f3838b02fd00ee60d803b061e015c5884099957e20e202bc03b108e20bc2a4810107a6102c41c82730706207c57c864f0ca618f434a83af056e02ec2d28842808b0fec2f8403b9836011404e83fb0ba6011412c803b013a0fec0358ad900ae040404f8099093a0d2400f819d0d0619ac0d5840a813b00ec12c85930202041404e849d081612f430d8ba703562dfc1db807c813b041401d8259008a0404163848f15fe32ac04f8ccb013a102c36e84390042119c0be42c787ce15cc2b085d315fe32ac04f8ccb013a102c0318abb0732008400f82c71a1504161f383e9020204141fe840b0c5211ec30d4105807609642c980450202110457f83fd093a0c9c20585d1020a186a01dc10104b20b8402b803a85c309640228101081609cc1fe82e108e6174a12ccc1b04b1119e226899c84e70f9c1f484950c3509660228101081617c41fd83fd0c520fa41f3861b0ea2187c698858704e508a625f8211196d037e28a80de808b040408d8229108e20bc12c8815081620e4283883907d20f9c022846684b308a412c45298236193212cc847105e046c41c82590442201a264cc1b16210e8e13f88708453306c1144045957603a4022821284532c440808ce50cae33d2080c5b507460404423882f1072132428383e907ce306c1148b1089930404423882f10721324283c8291a56135e60d88448993046c080882f1072211c36383a307d20f9c10984679a061f7a080cc1b020108a610b861f08ce183a099c92f027223f2080c133020208a223dc0cb08e60d8430f8b35199511ce3a8805282030f9c1f48133074611cc08084dc826711ec09944958ea2187a23dc3e707d20e8c2398ca5027911ce30f82830ef104ce1fd82e28263135c099813113e90f6e313816082cb32040b2422987f608a20b1c29502c50e8e53f857714e5040657f810116fd05fe29b83e903fa1a0c2aa817f177d04f609e813b13f10e66312857306710dde239847b09d50dbe284851d0c3200021a3c001054a141a0bcc17917fd0ce6239847b09dd023e23a847d09dd01c6038808e8623288c0a38a52861f2114423882f107234ac414430d819a32ac5bb831c85c704ec52242578276291a11cc5490a96200a0f9c0cd17c104162fb8b7e8103125430340399526105c5464005800a00e4284846f0b3e2c4400280390a1211bc2cf8d010102278a002c0390a3e120420f8425020a001413381f306ce08e2082c03913d20014040865e800b00e44f48001054a0014294840b0cbd001601c850908de167c0828421000a234428e851f0a2e14441d18257116a22945a288a8859731c403c8964854715242a58898847305ac1df8279047100e660d803884b7094430841d9899217720dbc251049e05220c4c50b0a2615ea0adc3610af505261bc837700d9044e0db80828223072401440d59546105c55540c383122b92040c40f00770b84205403980762c44296803b018603542058aab1566044454c8a7d1a5a0504205849f03b2164c54c8a7d0516135410c80810c16) (ReplayFast.packedGroup 6 0x1c00082a5065e0dbc0078096800f001c02989d30aea0dbc28f83fb07f231541a38c9b0106018c0308ae680a7001c029836f001e147c04b8347033e32945728c5519c9014e1b7800f00020a943548828800f30f4007806513a615d41b78001054a11fc20f846f084a001c5e78d1106660282003c4810a3e099c029836f0002107c2108ae504da315420085b118f60c4c0018c45189631a42238289000d0196240851f00ca099c00788150b7e33f204bc001083e33e4414408380020a9423784250372020a032c36f001e000415289331051012e025800080a7000416d82dd1391003e0078c4718a6328c224400f801e0194009805308ee147c23780970aee03f412084ee812f014c03bc47708de13aa007c065001e01dc2bb899480ef27ac007c06500020a9428f800f0aee311c03b83e118a62bd404b832f059602aa04bc5110a3e142409583fb0e160b942fd85d1055901de00785bd081d003e029846f001e02bc5de8202801f311c288850900a615f4032800f00ca04ac206840f0cc231842e8400f801e1744206400f8a2e3044007405380ca15cc4f580650ae615e423b851f08de014c00980fd048213c2029cc4700ca15e428f8af500ca0edc2b985790a3a11bc03b83bb177a25ec324805307f6178203bc1bb00ca15cc17c85110902142404b83e9081a174406380c500ee19ba029c0650ae60be4288847708de1424029803709e1025e0dd80650ae600041528477090211bc2788097065e13b40f88cba812f11dc04b81570819025e0ff840080cb01944f180650266314c032836f0a2214742108423033604dc4ec83cd0076025c64982cf0bfa318457f847708de343204bc51d0a2204dc1e689d908ee11fc1ac894315a62314122891080cb0dbc0008421038623ec4eb84ed026e019459f800d173a24b44a089bf121e0e5c1d68147031e2162032c1c311f613b405581370002275c16e82a508fe025c6408c1901a601941d58941121e30fc0a3810a80cb070c47d84ed01560004152807908fe026c0d4809700ca3204288851f0a2e108428482a109ce16f420541a988ee30e20cdc1a918aa066a0e1c36f038616fc1fd41c386de11bc284859b07f507060f18c0c83670334193860a835704ec49141a3893610ca0c1c4bf041101662f7805882bf0d4425e834b03f613c209cca91082e2a5a052cbc5014904b624e861d0911037e29c80de81c30af41d240b38a36038466240ab80020a9465d8cc7065d027e1a1827480ab007c00c801d039a0ca2025c2d305ba26f2019c4bb097a1042015c43f024e00a2009c18f0066070c009802b07c215c422e402b8066095c0c7812d0027063c01585570026070c019804b0a6615ec0e0825308aa0152025c033031e070c02580f9184202bc009815e8097063c01580130592165a022c139147d004e0c780330026070c0158ab304b201145f0804b07f501162a28c9a802700ac0e18033031e09642ab801315fe027c1ed804b038215ec29980448027070c0c7802b0066060c2f38c81009612ac03b855700260964193832107f614cc059857b015603e46104183831e070c015855700660f6c0e0857b015e14cc0e9405588b6165a015c02b00aa070c01985af04b2326a02ac24704c214cc01981c30056096458e809e805700ac01985ae8057063c2ab829d006600ac2c7818318aa14cc0718cd880570a740e1818f006600ac0d5404b8712068a015c25917c2072c09280790aae053c0aa821d0fc6012c0d9850d0a3e015408b86490af61314613802b07f6133c13d429d80661514130c18f0066074c21b85e7071214dc1f08c2707f9091e01984368387070c019818f0a6625ec22e41058a1a041210ec41304c1080e1fd825683a70fec2f341c38066063c4bd83fb151105fe1c482e905de0f2428283de82cf0abc2a083a682bf0fec673415988ea1c3a044c4bd0ebe13c2028c3c30782074a019c18f0066014404481bd04a613a417085bf03863392055c04107960f3467485190a3a02aa044c08900660b8a08ec0cb02cd00ce01985970b7e04740c780890aee0fec1c4855718ee140c01581aa823b00cc2204089831e014427285bf011100ce0bf818f080a014408e8159037a094c0af8ca503be012c26a8ca501962f8410181e309be13a42bb85570ade06140198503008e301c197809709060c2429183b11751080e101858f18aa01ca101c57707f6068e29b8c2682b3068c0ac411d823a31220d1c18f00a213540d1858f03fe01cc62a8ca518a507fe2c780cb1996315430541a389ca02220bfc15502fe1102044c12d0aae02220bfc155031e16fc2f8820307f9059e0398c728113059c1fd40518b7e0224028859682b304ec51d4089831e05640d181ab03fe15dc12c8c9b17c205fc12c8c9b03962f84009807918fe02240d98be701f21a0c4bb41ff827628e20d1c0510b2e063c2ab815902aa053c202805103fe15dc2ba825919362f8424f81ab0b26072c0d184ef09720cd4563804b0a0507fe0288a70839303340ff41a389a6003418e821c82b317c4028c159031e068c27182e70546014402180f9029603441b0405183460a8c173818f0b7e138c24e855708b211342b9845708a601440e48455197e25da0e4c40507f60e240e4850284070fec1958c7683932b1c14f83328347063c14e82e7034616fc0e483230405)) (q (ReplayFast.packedGroup 6 0x2df41cd86850d121e7c31e85c5093a016c56787a106ca024c61787ac80b7055c1b8807d0136016a006c00d03d90076006801c83ef00340fb402b801a00aa003c00d000d02e600680b8813b003404e40e1801a03820dbc00d036d056e006815a84b7003412d4005801a00120a4c00d0291084e006821284d700346614037801a00da018c00d0061017e006805e84c300341b04259801a0d4a0f2c00d064906d60068314834b00341434187801a0bca0b9c00d05e1058600682de828b003416c40bd801a0afa036c00d057900a6006802880a70034036401b8b7a006a023c1b51505010e54a8417151d006e00682270a72127425d8591003619642ad818705e20e4408e404181ae019200dc227169e14e424e85db051e16d400b8b8d034a16442a985b50b7a1a0c20686cb05420792006c00d0506003460d816d0ef100360068c1b0da9006625f80bc801b006c0208043001a011c34d400d801a1b6400d8041008600640b086cd0236151c5c786c0808f1c2c1ff401b801a1b6400c86cd0a8e006c0b986c116de1ae200dc01b001a102a00dc00d0db2006436685a50d1e1d4435984f90d81006602380ba801b1304366800d0d7a00642da840900361b0435a8d050522014c234401b803205542ed40198d361c2c02080430289003600d80190082010c006869b025205162de8144801b006c00c814107a2101c097800c84af153c21741ed8a720c94062413781e604da0ddc2cd17e215ea05ec49f0452308c0bb8211111a07b417b86688137301c04d40958b5a294200ec30b003a02f404a81ba800300040a241a38b7e117c29e81a284a719443498ac8848f1ea460d828310b5091603587a8821304245ec41e38466004a0e0c0e319b1015624f8054836b105c54241938a962e8203ec49d060e12f436f807d03c62dfa0c6c80910a220d4413829b1099032e06581c0823b0214094407387ee064a01fc11d00e600fa0afc93503690296052865c824320a414188c88223155c29b8389018903b63ee87d302be1f9c245818d04e21f9412380ed0fb6094c09081110fa22d2414a87d9153a2bf420282450fad094e0af87e70162194c25287d915fa26943ea40ed848e1f4c0af87e70fbe02c431c86370ca609c43f2818d0a922be43ea8afd04d61f642528b49024203b2123c7d304e23012122c24502be1f9c3ef80b10ca6196c25986310b8a1f5419e833f1582305c0b8816f05ae31d42ef874707b109160af84970fcd057e0af87d1048a1f6c2a88c150fa608842c6818d0d421e143eb87dd07060d4c3f0841b0cea193c689415f8b72057a122cd23182903b61c1837f07aa03b41ce42418bf213940824235839a17c2107cc1b07fa17c40aa8b3a8413135406342038b2e073660d83fc823f152458583830d19044608f81210f2d02f60e68110801702f419d800a83ff12f41af41fb81c604a2083c4b3020d034e24f80d283ef155c16f814682bf1f9413887d2800300040af4055800201520d9c0010365027e000809e83e3000426d41c980020722059c001016504b6000812c81bf000406f40578002015a07dc00101f501ce0008072823b000408e41e580020cda0f1c0010b910776000830c83b7000413a41d3800219020e1c00109c106ee0008276836b000464341ad80020faa0d4c0011751069e00082ea8337000466240dd80020372073c00101cd03fe00080fe831f000411a418b80022da20c3c00105610606000860a82ff000468f417b80022c8a0bcc00119d90216000808482ef00045f641578002325a0a3c00103ed01f6000807c81c700040714137800214ba099c00106590436000820e821700041cf40eb80022ba206bc0010765034e0008aee818f000424440c58002148a05cc557013902ae24b88348137000425e8475090e026a050c4bf1a1d026e0af835c812f00042c8859c80571f8c0154083893213ba03bc177030101c63cc827d0f5d012e0da81a0808b0114503403f83ca332a01ec2f502fd00d605c807080130f8c0044031893e0aa2017c1dd02f1003e2a9853a801b01042f940098516113a003c0cf05ea0c62001c5d70f5e09c43ce4001801a00bc00380350ae6000428f841f048203f44ad871b007e2662000c035001a13a4017800d0482256c28f80fd001e00041528003065e0acc000841f0ff21fc415387ec800700c41d48001054a11fc006846f09ea0c4c017824112b6147c07e8007006a15cc007841f0842108c1ca8c7707ce0fa44ce81b10ff21fec0d6803d000600240d389c28063306c003840107ce0fa4017800d0482256c28f80fd001e187c0184035805e266a018c0a70ff900be006842508422ebc0de80070af2045c2bb800f0a22142401880cf006a0d5c0174031800e15e42bb8076805f10840c586cc801b001c4c5857712f900260868920800f001c4be85090a22001c2bf84e505a1001e04b8575000e0024006808309d21702006c575083e13a40ed4009838631940038009012e04dc0068187009600bc0018575000200c415285110a3a145c20f8421084a142466380a1037205ec5e78233175e25a42e585e501350286240846f09d207aa04dc00113ae24b45fe8940812f070c4f44009838627a400384e9038627a42ba800306de003c00089d7125a254c16e839700121adc06b4065881a0a3c205405381d61ab2003c007187e) (q (ReplayFast.packedGroup 6 0x29ca020c033049e001c29c84590d16160c2de8c1b012100ce60d8007044e14e42c981490082155c0a281730222069406283f7071e012457a8ae500ba014c07580ab167e00cc05d8ae1040e0a642de84030312327c0f840538292306c1e582e900a603341ba8597193e076c0864049836a0122020c0410b6a052460d800701210106020805306e60052020c375002b102c03285da800f089c29c859305ea038457a8ae5022e001c0dc8053002a0dd42bc85771672040c1dc82b5040e0a6402085b281c303a41dc847d0fc62dec11380e081d30bd411380e902aa2bd4067800706f2306c1fe8a7c81d3089c66782670bb211f4070caf515ca001c0dc81910aee322206cc1bd078d033e12d8af4815b10a403540ab844e051410e40a5814a078c26140a78a7216042aa81a081332974001409187fa0012040ccb517cd01f603f844a80bf1274199402380fe008c070405b81221f3400d805f04b2016a02fc5910b7a01f202dc05f0f7a006c04887cd00b61f2c21a8527010213cc0c287c08123024460184348123006c02f842711721f2c0408527157e2c645be87c10f7a19fc4c68ab90b4a1f2203ec07d174d017e00d8099117220f202dc53d0b31006e00d805f00b60a043e6401b8036029c02dc05b07ea017c4288c1d0dfd006e00d805a80bf024402f80ad180602040558434815b0a0402f40ab8a4e064a04cc2810f85024602f82810f6d017e1fa80ad1036017c1fa80ad10361f2c41e82310d221a4c2c480ed013220d41c18497104e300c42488090156024401e40ab8c0a04044268555028e061c66f409987ea02b43e5881b107a08c43498b430bd2164c189839507560e242ab81111012051c116803d013221242488ac3085a041c22285cd04ae056a02fc49d0b260fd441e809d097e017c4138111015502b612a805b87ea076201ec03d0fde1fd40a187ff18361ff402d8b1b0fd9016e3fa803d0fde050c3ff8c1b0ffa0c042598b6716321fcc24687f9180606b201ec7f502861ffc35186a703da024c01e87f30a920e0c5b88655015a1fac06787f107f60fe41ea805b094e106416a809d02d605c40b780ed096a2f0c6818b6701621a4418283030c7218341bf80d9024600442fa85ed0b9e04240cb82230491033e3fa803d0fe60e0c0a187ff03da033c07680e90ffa0fd43f68af7162a1a3c0fa40e9815a1fac0a187ff0fea00f43f9838303da15245b8867f0b2a2df41fe81670ff1033e0a187ff0fea00f43f9838303da15245b8867f096a2d9c58582ff0d261fb45a183f50ffa2df43fc8b2d16621fec222843b0fd102b660d82710ff9016e1ea854915ae047c31d8463094100f63fa81430ffe00f4202800300b61fac2218c1b0ff9016e0a187ff03da306c3fe83fd060e062c07681e5175900f6049803d02d6000a01ec03d08aa06b201ec03d131a1fea01ec1430ffe1fa42a580f10b4a1a44306803d056e08143f58221049500f60a187ff0b4a1a4430687e90a9603c40f6803d0442093407a819907f203b41838362807b050c3ff87f50b4a1a3c58a86910c1a1fa407c80f1028207b435186a70fd6016c1b180ad157603a4183835b019e0fe401e81b080b7152c0768199049a1404112822300b60f72102c5a50d262d0c21e8257032a03a407641ed82861ffc0f681f588561fa20f6c1e511721ff20f2c68f0b861fd43388b7d160e1fc43fc8c030fd9050e2de83bf02860da4076414382861fcc1df8d270fde1fa40f287fb033211a43fa41e5877e349c3f784b702862d2c14787eb0fea07140f280170fd907962c681430fe62be432982fd0ff22b7405b41ad98361fc40a187ff0fea1ff43008b6e828712ec2de8603077d04360498429156605241fe40b5816a12f408640718a7201c2084c1430211037e28d80de81870f9c1f48052801b079400680c302c1068e28785190799063e0b5809280170b54005413788b60fea09ac0cd00a5037629b80dd12f5048609a813b145d024e04980ed09ae048442385db051a190a090c4d70c86306c26b88390b5204840c78137105d063e264809301da12fc06982fb09ae20e40e3849f0d020e0c3478b07162a207c1f9805f0236099a09bc3890aae068a049c4d719c604dc40a8227012605ec0fa81411836302c5884093826e205460d84bb0aa606b40498b1082f705ec123818f09ae06b432b82810f8906b63fb827d09ad063e122817b09ae155c0c783890347051c671418f8b6a211c26b8839183616a4090417b902a04de13884d681ab04dc12340398072055406a4167894602720adc827058a213209fcc1b106a09c4408402b845e00aa09bc16d00050276183818e8137282c09f8a428107114c041408b8fd6204409b880e80e30274034815a80b7022c1f6400398361ebc02d87b1000619fc55c842b0f35000e2ca828116fa1e543d580710a86000a038c59500e1016e2de805a81272dec66785390b22127c04281ac80b7068c02d84c701361ebc001828102f61e5202dc05b081a16d202dc09b0126111402d81a30f5e0e241f08c7702ce0a940f6409b80b6068c3cf809b0f4a0ff40c2409b81361e9a0f6c23b0f55026e0d187af164a149c12c87aa8127016c04980af0f49024e10285b480b71e8c02d87a5069e1e843d3865b0ca61a240d187af04b22ed43d5405b848e1e8c1ea81a30f5e16442da82590f56) (ReplayFast.packedGroup 6 0x3404c803d0a9610ac10f83c50d220244306852508a9009e0e585930006125c04281570a6a020200fc4bb0aa6069a007c01d165e00742c9800f0ac215b40fd401d893e072c2c9808700f2009a007c5bd003a103c00285bd01aa072c2c98cb3039a0ea402b801f04ba01140078298808b14dc07180c5021602f4060805e803b16f40e585930aae01140ab8cb30822038400e80e4808b16f42ab80d519660734022807d01c901162ab81cb0b26104402a81d302c22f0200ac04d002a000200ec4ab003900860a080a4803b008400e40358aae098a019c38107ae02c4040865302ae2754042402d890e220200fc1cd093a050415d801f0e4a00b408e84b904de29b4188402d839a007c29b8313072a036c1c68a27074e0c8c3368094803f073424e8537028204ac15d807f006604a401a80e3012614dc28980e90089000e028827d05020a0c01e8047000632d40768069051e01742a1801f01ea201441d85591655007e028827d050600f4023800300ba00342a1828100d20a3c13880f3005a099c08d801f106e212c61d8b0116f9007e028827d050600f4023800300ba003413880f3005a099c08d8239171d003600f855700190176141805104fa00f40238003050201a4147827101e600b4133811b196a03b42c987c300ba1f342a58bc31a061a3c3e0820d02221efa016c283008e000c028828104fa00f4034828f196a03b40e581d503ae1f0c3e681f7096a1f0405f8d2b005901a665a80ed07721f8c5c88b7b03ae046c3e181f70f82340c2ed87cc80a30a0c000404f87160e3403b806c808f050401b401780d201841f280b8801f084425f82290abe329a000c00f0b7a011c07684bf0002016c05b849f0422071c0f5801715c2185c121855d052e0574539857501f5005e24f81c716d612fc22680bb01420ba40e480cd0a36033a007c05b00a2127c027806f0b6a176c25d80ed0002003c1498099010a101c026813f0a72171c044844d002e11441bd406f84e20002028c04f01da011e0008271038a019404c84b516561a4c30288bd008e0222027c1fd097e016c24f8229038e07245b5400181260144037881d0b22013c2a985b50b7a100c204805b02be04ac001849f00010146037881d037e022c028852700e9022e0df848d00eb096440b4051901a01d4037881d0aa6164402781bf10260a1460984f3101e0df409f808b0b6a16f406e83e1046602bc1e7810f00a101d6406806f103a06fc12c85b5102e101c409848d0a4e13cc09f406f837e01bc40580ef101a01d4409867f160e0bfc32585a50c7e07e44c6813e81df06fc037880b0926041c25985a30d261a3c31685c3062e03bc1528633102d01d60df806f10162ccc077852b102e00f4658805a80df01bc0df8c03102e1234083810300e9041e0df85490a8e04fc0fc898d101a2c644094103902606fc08188170a4e2df455f867f027e2ae42d286228207300c037407580de06fc40684b30b461a3c2e18b7d1806205a037c1bf101e01bc03a400d8b26003207dc49d036e13ba011caf5004604542fc40f5907e05b446b40eb994207a46978c3508c20bdc09a40e98752309c0e6401b9836006a05bcc1b016d01ce60d807281c3306c16440df983618a206ccc1b08d9035e60d86fe8197306c36740b5983620f2055cc1b0f95026660d8808812f306c41a4091983620aa044cc1b1099021660d88268103306c410407b98361b4a032cc1b10a1002e1d6800a80b3056403d884e8017002c2f1805880bb306c3db828310c1016e60d81d8809b306c009803d016e0132016c02d0f75014e0098036804f08240f7401f999e049c0fb400d804e007c00640498a2a15a457a4047833212c4582404184fe09e401e4037802a063c06a403580fe04a407b842901ce011a00dc3fd00360fea017c57715e900b602d87be8047037c57a401582d20352004c0070012089c21c802d000e00240ac83b9044e099c01a802f196e008c29c85930aae038c00a89168047001c004802f09e2127465b85b702b20ee41138267006a307c29c803700820ff42a9809700e20e4c01180d0806f13c424e85b5012100d621c844d08ae05440a68155011200d2017c007001210e42268457044e056413383b9097a00bc15a814d02aa00d64bb80ac805f001c1138439005b15e457a4009844e00245a784bb15ea0364003802d0436096c24f8c2a805b002425d8227005a036401783b9000e05f4572828f043232cc0c8402f84be176a016c22715ca001c01682668013089c5728007001200bc1334009844e2b940038009077200be23e802d82fa00ba004c22704be00d4004802d043a155c14c821500e100b60038009044e2bd402e802d0852012400480070852089c5728141196a05ec06585ae801300d41d5822715ea017401680070a72164c08b805301ae03ec28983890012084c01b8299028204dc1b640538ad2031201ac22704be010401a822715ea01740168ae5033e04f404c403580a600b41138ae515ea307c0038539028232d404080cb0d0616bc2b4857901da0ddc0ff81bb031a0a043ab8a2d006a2842029c25f044e2bd40038041085201ac214805d005a012652e82468083087420740338b260d140648179016900561138593025232cc21882b90109001e00382510401001e019824f000e14e422c868b044e03640208613002a)))) (q (q (ReplayFast.packedGroup 5 0x94400180170972009a00cc0150a72007c001401780c2005c08a802300320054128849f0006009e0598af4804700dc00b83e900060554010c3a91675005e01b801504a2000c00b814f0231005e01b849f002a09440338003002e00ec013814b029a060c010804309c6008a013c01504a2046200cc037097e12f40b14017802a094429c80030aae005c34580f9099a068c0d440138752165a001c003046a146c23c8019006e004c01f803d03f9000e0228003039a174a001c03f006e0114001849f006600c406380190026072464086250672341c2ba844d0095000e0228027000600fc01b8013199e010414a81648063009c01f80370026333c25f81cd00610116013803f000600dc0098ccf0066055c02284bf04160102022c5f1000600cc09984dc804f000c2da4019800600fc01b8013199e16d40224003807e00642de8003199e011400c85bd006617c41d481cd008e009c0ab831f18ee102a013c0470032000c01385f1039a0ea401f8ccf0a7216f4019817703a6010414a8c4908160cac2ff8584808f006400185f1039a00fc23c851b007b00f457a4031852a132a013c03f0006333c00c85bd052e0482001c0190b7a00fc0198013002a000c14c826900621042001c0150b2600fc24f80190b7a00cc009840f01aa12fc2088027013e027407f85d3030a02840c080730ad6000a00cc01900a600fc10b8219199e01142a9807101860ea42f84045807e3094090401980a607f4022803f0032333c14a8120803307f401f80190be1011601984bb0be204b40e6403f8066014c5cc805a8067121423e80330be2110401f81dd16ee0164047808300c615d401b823d0025010614a81308067121c23e80d3002a12142f8844103be07840f381b304a200cc075403d836e00ce2ba8ca6804f10440ab81cc80430a5454e401b87160ea2008c3a90a6e03a2001c06102fd000601b8001000602d4001802100ca0044055801b01da12d45d686930c0a19140ca8099020200f200dc0110036000c0138227197a046c04c81d100060084032859307e202c401980810ca602440c582fb0f9e061404b403d8d060222013c0110006010405540218006035c60e800080230004001801100ca307406b4011808a000c05a81cb0b26004401881d302ae0d3404080bb0112151c25680270cf2025c08880908023000c05a8085060212cc02285a104aa032c03d84110816009c0a086570aae2c5c1298099007a18bc2a5842b043e0f142328691170209cc0488385070e1824306811b01e200841f08615046e0b1c0ba82b704ca00441a080a301d9011600180b5000616d40328027012e00dc00185b500ca) (ReplayFast.packedGroup 4 0x9bc641846b14a6288c545800b0135007e00a8019002e093c01b80130a72000c0aa820f093a052400f8021097a102c20a85570381008600a85390006066c0d480e70ace13aa00fc037000605540d54019800616d461985da802f005c00c824115ea005200cc017006e008401d8013002a008c00c802704c2007a013c00302a603240214019806e005c010803b0046000c00980150a7225fc0138261005a033409c84d90abe0062016c9470c560732013c017003e0052011c027000605440114027802a009c22c81af0bf203f2013c015034211340534023852a12fc2ae805a8043005429c80030aae1a2c2bf84d9089a012c26684e500420a540a6815102aa00b40e74021802a14e434585570afe138c272801304c2000c01080db029633640684021802a14e434585570afe138c272801304c21134001802102a602a401a40218aae005429c800301a225fc0e04019899a06a200bc0170b2e005457a822b19b2000a00bc01515ea0ea41f0851b002a012429c80030382037c205813c80270054001806700c2094400b8c9b047a2bd422985f907d2004a00bc49f002e005429c80030032139426881fd004215940d44021802e0064272801504a2041457a4019802a094400c801f8bf22bd200cc01707d2127c00c8c250041005e24f8019002a)) (q (ReplayFast.packedGroup 3 0x5429c8003002e007c005847108f2120c287851903fa2fe42bb85750022008c07b84ef00d6068c1e4814b03fe00840e680250d060b0410984f68043165c008c019002e002c0fe85770a32007c00889e48017006400b80150a72000c0058023004e00840e08202804312fc24e80208047006400b8015000606dc0f982028017006400b801500060a5400581b703e6008a005c00b004f007c00c8017006e158c2ab85690159002e00a853900060704013849d0015009e00c8295004707344a3400b8032005c0108003002a14e4071812f00fe007c04381ff0382093c5fc819d0d060a5401b8141002609ac01280d90752) (q (ReplayFast.packedGroup 2 0x49c0098007028e002c11387e3005e0042003c00b006e30742ab8561000a157c2b18013006e0ea40e6849d001600ac3f183b9000e08fc1558113011d004e0058227005e000c0058007006e05540a6801301c201ac09d808c802700dc0058003000e00e42644011801600a40fb801b0009002e00c80370026) (ReplayFast.packedGroup 1 0x8053001608040058593000e0024113802f0006003c2de800d000a0ea400e804f0385001e0058009001600dc60e8003024a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17931 : (runProg 6 (evenMask 217) (s17931,get4 s17931 0) p17931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h47 h64 h74 h78 h91 h96 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17931 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4799 u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1163,(R Z6776 u47 47),Z1163,Z1163⟩,(R (R Z2400 u78 78) u112 112),Z3489⟩,⟨⟨(R u65 Z213 65),(R Z5333 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z7719 u28 28) u46 46),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u117 Z2748 117),Z3874⟩,⟨⟨(R Z543 u91 91),(R Z6028 u64 64),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u53 Z1885 53),(R u57 Z2928 57),Z4198⟩,⟨⟨Z859,(R Z6462 u24 24),Z859,Z859⟩,(R u57 Z2089 57),(R u124 Z3102 124),Z4674⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4847 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),(R Z7003 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 (R u117 Z2544 117) 121),Z3641⟩,⟨⟨Z289,(R Z5501 u91 91),Z289,Z289⟩,⟨(R u65 Z1700 65),(R (R Z7831 u47 47) u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2784 117),(R Z3984 u78 78)⟩,⟨⟨Z615,(R (R Z6126 u28 28) u74 74),Z615,Z615⟩,Z1959,(R u121 Z2944 121),Z4308⟩,⟨⟨(R Z967 u91 91),(R Z6578 u31 31),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2173,Z3211,(R Z4740 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4883 u78 78) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z7160 u47 47) u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,Z2661,Z3725⟩,⟨⟨(R u4 Z347 4),Z5671,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1799,(R u117 Z2843 117),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨Z705,(R Z6218 u46 46),Z705,Z705⟩,(R Z2003 u47 47),(R u121 Z2980 121),Z4402⟩,⟨⟨(R u68 Z1016 68),(R Z6642 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2226,Z3323,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5100 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1495 u94 94),(R (R Z7366 u31 31) u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u53 Z2726 53),Z3789⟩,⟨⟨(R u65 Z430 65),Z5954,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u4 Z1836 4),(R u120 Z2901 120),(R Z4094 u112 112)⟩,⟨⟨(R Z753 u80 80),Z6378,(R Z753 u80 80),(R Z753 u80 80)⟩,Z2028,(R u124 Z3084 124),(R Z4594 u112 112)⟩,⟨⟨Z1108,(R Z6688 u64 64),Z1108,Z1108⟩,(R u124 Z2271 124),Z3386,(R Z4778 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4811 u78 78) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1179,(R Z6874 u46 46),Z1179,Z1179⟩,Z2447,Z3566⟩,⟨⟨Z225,(R Z5401 u112 112),Z225,Z225⟩,⟨(R u30 Z1520 30),(R (R (R Z7729 u28 28) u46 46) u64 64),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u117 Z2752 117),Z3878⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z6054 u24 24),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R u117 Z1903 117),(R u121 Z2932 121),Z4252⟩,⟨⟨Z895,(R Z6486 u24 24),Z895,Z895⟩,(R u121 Z2112 121),(R u57 (R u53 Z3116 53) 57),Z4702⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4861 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1270 121),(R (R Z7031 u46 46) u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2576,Z3651⟩,⟨⟨Z316,Z5549,Z316,Z316⟩,⟨Z1734,(R (R Z7841 u47 47) u64 64),Z1734,Z1734⟩,(R u117 Z2788 117),(R Z3988 u78 78)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6146 u74 74),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1966,(R u57 Z2952 57),(R Z4326 u91 91)⟩,⟨⟨(R u4 Z973 4),(R (R Z6598 u31 31) u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2187 u74 74),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z4744 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4892 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z7184 u46 46),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R (R Z2691 u56 56) u60 60),Z3732⟩,⟨⟨(R u68 Z367 68),(R Z5772 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1814,(R u117 Z2847 117),(R Z4026 u78 78)⟩,⟨⟨Z716,Z6242,Z716,Z716⟩,Z2010,(R u57 Z3011 57),Z4418⟩,⟨⟨(R u117 Z1056 117),Z6654,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2236,Z3341,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5109,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1499,(R Z7500 u64 64),Z1499,Z1499⟩,(R u53 Z2735 53),Z3806⟩,⟨⟨Z461,Z5974,Z461,Z461⟩,(R u68 Z1851 68),(R u120 Z2905 120),(R Z4130 u91 91)⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z6402 u24 24),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,Z2052,(R u124 Z3088 124),Z4620⟩,⟨⟨(R Z1123 u94 94),(R (R Z6698 u46 46) u64 64),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u124 Z2284 124),Z3422,(R (R Z4784 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4817 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 Z1212 120),(R (R Z6882 u47 47) u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2451 u109 109) u112 112),Z3579⟩,⟨⟨Z250,Z5417,Z250,Z250⟩,⟨Z1599,(R (R Z7786 u31 31) u64 64),Z1599,Z1599⟩,(R u53 Z2760 53),Z3883⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z6090 u47 47),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,(R Z1919 u109 109),(R u121 Z2936 121),Z4266⟩,⟨⟨Z913,(R Z6514 u28 28),Z913,Z913⟩,(R u121 Z2125 121),(R u121 (R u117 Z3142 117) 121),Z4730⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4870 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1282 u91 91),(R (R Z7064 u46 46) u74 74),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2607,Z3686⟩,⟨⟨Z329,(R (R Z5559 u109 109) u112 112),Z329,Z329⟩,⟨Z1761,(R (R Z7847 u47 47) u64 64),Z1761,Z1761⟩,(R u53 Z2819 53),(R Z4002 u78 78)⟩,⟨⟨(R u16 Z653 16),(R Z6162 u74 74),(R u16 Z653 16),(R u16 Z653 16)⟩,Z1972,(R u57 Z2956 57),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z1002 68),(R Z6614 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2212 u47 47),Z3257,(R Z4750 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4903 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u124 Z1436 124),(R Z7259 u31 31),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u124 Z2700 124),Z3738⟩,⟨⟨(R Z384 u80 80),Z5809,(R Z384 u80 80),(R Z384 u80 80)⟩,Z1818,(R u120 Z2892 120),(R Z4042 u78 78)⟩,⟨⟨Z745,Z6274,Z745,Z745⟩,Z2018,(R u57 Z3015 57),Z4494⟩,⟨⟨(R u117 Z1064 117),Z6666,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2240,Z3355,(R (R Z4769 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5177 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R (R Z7639 u24 24) u28 28) u46 46),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R u117 Z2739 117),Z3833⟩,⟨⟨Z493,(R Z5994 u31 31),Z493,Z493⟩,(R u68 Z1859 68),(R u120 Z2909 120),Z4150⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z6426,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,(R u120 Z2059 120),(R u124 Z3094 124),(R Z4628 u109 109)⟩,⟨⟨(R Z1127 u94 94),(R Z6712 u64 64),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2319 u46 46) u47 47),Z3430,(R Z4789 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4821 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u120 Z1224 120),(R Z6928 u46 46),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3613⟩,⟨⟨(R Z275 u78 78),(R (R Z5474 u91 91) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z7791 u31 31) u46 46) u47 47),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u120 (R u117 Z2780 117) 120),(R Z3974 u78 78)⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z6106 u74 74),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,(R Z1948 u46 46),(R u121 Z2940 121),Z4290⟩,⟨⟨Z935,(R Z6526 u28 28),Z935,Z935⟩,Z2152,Z3205,(R Z4735 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1316,(R (R (R Z7107 u24 24) u28 28) u74 74),Z1316,Z1316⟩,Z2634,Z3713⟩,⟨⟨(R u4 Z335 4),(R Z5567 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1782,(R u120 (R u117 Z2833 117) 120),(R Z4012 u78 78)⟩,⟨⟨(R u16 Z663 16),Z6182,(R u16 Z663 16),(R u16 Z663 16)⟩,Z1977,(R u124 (R u121 Z2976 121) 124),(R Z4368 u91 91)⟩,⟨⟨(R u68 Z1010 68),(R Z6628 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2221,(R u124 Z3291 124),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5012,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1473 u31 31),(R (R Z7287 u46 46) u47 47),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u124 (R u120 Z2710 120) 124),Z3763⟩,⟨⟨(R u1 Z398 1),(R Z5846 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u4 Z1828 4),(R u120 Z2896 120),(R Z4048 u78 78)⟩,⟨⟨Z749,(R Z6354 u24 24),Z749,Z749⟩,Z2024,(R u121 Z3036 121),Z4530⟩,⟨⟨Z1076,(R Z6678 u47 47),Z1076,Z1076⟩,(R Z2266 u60 60),Z3376,(R Z4774 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5297 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z7674 u24 24) u46 46),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R u117 Z2743 117),Z3861⟩,⟨⟨Z526,Z6010,Z526,Z526⟩,(R u68 Z1864 68),(R u57 Z2917 57),Z4170⟩,⟨⟨(R u65 Z843 65),(R Z6446 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u120 Z2072 120),(R u124 Z3098 124),(R Z4668 u112 112)⟩,⟨⟨Z1156,(R (R Z6745 u47 47) u74 74),Z1156,Z1156⟩,(R (R (R Z2396 u78 78) u109 109) u112 112),Z3469,(R Z4793 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4804 u78 78) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1165,(R Z6778 u64 64),Z1165,Z1165⟩,Z2444,Z3500⟩,⟨⟨(R u65 Z214 65),Z5334,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R (R Z7720 u28 28) u47 47),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,(R u117 Z2749 117),Z3875⟩,⟨⟨(R Z544 u91 91),(R Z6030 u74 74),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u53 Z1888 53),(R u57 Z2929 57),(R Z4226 u112 112)⟩,⟨⟨Z864,(R Z6470 u24 24),Z864,Z864⟩,(R u57 Z2095 57),(R u124 Z3103 124),Z4686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4848 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1250 57),(R (R Z7006 u31 31) u47 47),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 (R u117 Z2550 117) 121),Z3642⟩,⟨⟨Z297,(R Z5508 u91 91),Z297,Z297⟩,⟨(R u65 Z1703 65),(R (R Z7837 u46 46) u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2785 117),(R Z3985 u78 78)⟩,⟨⟨Z620,(R (R Z6136 u31 31) u74 74),Z620,Z620⟩,Z1961,(R u121 Z2945 121),Z4310⟩,⟨⟨(R Z968 u91 91),(R (R Z6586 u31 31) u46 46),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2183,(R (R Z3232 u47 47) u64 64),(R Z4741 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4884 u78 78) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1338 u74 74),(R (R Z7164 u47 47) u74 74),(R Z1338 u74 74),(R Z1338 u74 74)⟩,Z2665,Z3726⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z5707,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,Z1802,(R u117 Z2844 117),(R (R Z4022 u78 78) u112 112)⟩,⟨⟨(R u16 Z706 16),(R Z6222 u47 47),(R u16 Z706 16),(R u16 Z706 16)⟩,Z2005,(R u121 Z2981 121),Z4404⟩,⟨⟨(R u53 Z1027 53),Z6646,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2232,Z3331,(R (R Z4760 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5106,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1496 u94 94),(R Z7388 u46 46),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u53 Z2728 53),Z3792⟩,⟨⟨(R u65 Z431 65),(R Z5958 u74 74),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u4 Z1837 4),(R u120 Z2902 120),Z4102⟩,⟨⟨(R Z754 u80 80),Z6382,(R Z754 u80 80),(R Z754 u80 80)⟩,Z2029,(R u124 Z3085 124),(R Z4596 u112 112)⟩,⟨⟨Z1114,(R (R Z6690 u46 46) u47 47),Z1114,Z1114⟩,(R u124 Z2276 124),Z3390,(R Z4779 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4814 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1180,(R Z6875 u47 47),Z1180,Z1180⟩,(R (R Z2448 u109 109) u112 112),Z3574⟩,⟨⟨Z228,(R Z5402 u112 112),Z228,Z228⟩,⟨Z1593,(R (R Z7779 u31 31) u47 47),Z1593,Z1593⟩,Z2753,Z3880⟩,⟨⟨(R u4 Z555 4),Z6070,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u117 Z1907 117),(R u121 Z2933 121),(R Z4254 u91 91)⟩,⟨⟨Z901,(R (R Z6490 u24 24) u64 64),Z901,Z901⟩,(R u121 Z2117 121),(R u57 (R u53 Z3122 53) 57),Z4704⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4866 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1271 121),(R (R Z7033 u46 46) u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2581,Z3671⟩,⟨⟨Z322,(R Z5551 u109 109),Z322,Z322⟩,⟨Z1743,(R (R Z7843 u46 46) u47 47),Z1743,Z1743⟩,(R u117 Z2789 117),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z6150 u74 74),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z1968,(R u57 Z2953 57),(R Z4330 u91 91)⟩,⟨⟨(R u4 Z980 4),Z6602,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2189,(R (R Z3237 u31 31) u47 47),(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4893 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z7185 u47 47),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u124 Z2694 124),Z3733⟩,⟨⟨(R u68 Z372 68),Z5782,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1815,(R u117 Z2848 117),(R Z4030 u78 78)⟩,⟨⟨Z742,Z6262,Z742,Z742⟩,Z2012,(R u57 Z3012 57),Z4478⟩,⟨⟨(R u117 Z1058 117),(R Z6658 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2237,Z3351,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5113,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z7604 u31 31) u64 64),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,(R u53 Z2736 53),Z3808⟩,⟨⟨Z462,Z5978,Z462,Z462⟩,(R u68 Z1853 68),(R u120 Z2906 120),Z4134⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z6414 u31 31),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,(R Z2053 u56 56),(R u124 Z3089 124),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨(R Z1124 u94 94),(R (R Z6706 u47 47) u64 64),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2290 u112 112),Z3424,(R Z4785 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4818 u78 78) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1215 120),(R Z6913 u46 46),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R Z2452 u112 112),Z3591⟩,⟨⟨Z254,(R Z5422 u91 91),Z254,Z254⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z7787 u31 31) u46 46),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2761 53),Z3884⟩,⟨⟨(R u68 Z580 68),Z6094,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1924,(R u121 Z2937 121),Z4270⟩,⟨⟨Z914,(R (R Z6518 u28 28) u46 46),Z914,Z914⟩,(R Z2131 u109 109),(R u121 (R u117 Z3149 117) 121),Z4732⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4871 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1288,(R (R Z7065 u47 47) u74 74),Z1288,Z1288⟩,Z2608,Z3689⟩,⟨⟨Z330,(R Z5560 u109 109),Z330,Z330⟩,⟨Z1762,(R (R (R Z7850 u46 46) u47 47) u64 64),Z1762,Z1762⟩,(R u53 Z2820 53),(R Z4004 u78 78)⟩,⟨⟨(R u16 Z654 16),(R (R Z6166 u64 64) u74 74),(R u16 Z654 16),(R u16 Z654 16)⟩,Z1973,(R u124 (R u121 Z2973 121) 124),(R Z4350 u91 91)⟩,⟨⟨(R u68 Z1004 68),(R Z6618 u47 47),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2216,Z3258,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4914 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7262 u31 31) u47 47),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u124 (R u120 Z2703 120) 124),Z3739⟩,⟨⟨Z387,Z5810,Z387,Z387⟩,(R u4 Z1822 4),(R u120 Z2893 120),(R Z4043 u78 78)⟩,⟨⟨Z746,(R Z6278 u46 46),Z746,Z746⟩,Z2021,(R u124 (R u121 Z3026 121) 124),Z4506⟩,⟨⟨(R u117 Z1065 117),(R Z6670 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2242,Z3359,(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5181,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1505 30),(R (R (R Z7640 u24 24) u28 28) u47 47),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u117 Z2740 117),Z3835⟩,⟨⟨Z512,Z5998,Z512,Z512⟩,(R u68 Z1860 68),(R u120 Z2910 120),Z4154⟩,⟨⟨(R u16 Z780 16),Z6430,(R u16 Z780 16),(R u16 Z780 16)⟩,(R u120 Z2062 120),(R u124 Z3095 124),(R Z4642 u109 109)⟩,⟨⟨(R Z1128 u94 94),(R Z6732 u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2320 u46 46),Z3441,(R Z4790 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4824 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1229 u96 96),(R Z6929 u47 47),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3620⟩,⟨⟨(R Z276 u78 78),(R Z5479 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z7793 u31 31) u46 46) u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R u117 Z2781 117) 120),(R Z3976 u78 78)⟩,⟨⟨Z599,(R Z6114 u74 74),Z599,Z599⟩,Z1952,(R u121 Z2941 121),Z4292⟩,⟨⟨Z940,(R (R Z6530 u28 28) u64 64),Z940,Z940⟩,(R Z2157 u46 46),(R Z3206 u94 94),(R (R Z4736 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4877 u78 78) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1329,(R (R (R Z7124 u28 28) u46 46) u74 74),Z1329,Z1329⟩,Z2635,Z3718⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z5570 u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,Z1787,(R u120 (R u117 Z2834 117) 120),(R Z4014 u78 78)⟩,⟨⟨(R u30 (R u16 Z664 16) 30),Z6202,(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,Z1984,(R u121 Z2977 121),Z4382⟩,⟨⟨(R u68 Z1012 68),Z6630,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2222,(R u120 Z3292 120),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5040 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1484,(R (R Z7289 u46 46) u64 64),Z1484,Z1484⟩,(R u53 Z2721 53),Z3778⟩,⟨⟨(R u65 Z424 65),(R Z5852 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u4 Z1831 4),(R u120 Z2897 120),Z4054⟩,⟨⟨Z750,(R Z6358 u28 28),Z750,Z750⟩,Z2025,(R u121 Z3037 121),Z4546⟩,⟨⟨(R u30 Z1093 30),(R Z6680 u47 47),(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R Z2267 u60 60),Z3382,(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5312,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R (R Z7678 u24 24) u46 46),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,(R u117 Z2744 117),Z3866⟩,⟨⟨Z532,(R Z6014 u46 46),Z532,Z532⟩,Z1871,(R u57 Z2920 57),Z4182⟩,⟨⟨(R u65 Z845 65),(R Z6448 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2078 u112 112),(R u124 Z3099 124),(R Z4669 u112 112)⟩,⟨⟨Z1158,(R (R Z6747 u64 64) u74 74),Z1158,Z1158⟩,(R (R (R Z2397 u78 78) u109 109) u112 112),Z3470,(R Z4794 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1177,(R (R Z6852 u31 31) u46 46),Z1177,Z1177⟩,Z2445,Z3540⟩,⟨⟨(R u65 Z218 65),Z5338,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u30 Z1518 30),(R (R Z7724 u28 28) u47 47),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u117 Z2750 117),Z3876⟩,⟨⟨(R Z545 u91 91),Z6038,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u53 Z1891 53),(R u121 Z2930 121),(R Z4228 u112 112)⟩,⟨⟨Z882,(R Z6474 u24 24),Z882,Z882⟩,(R u57 Z2100 57),(R u124 Z3104 124),Z4688⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4852 u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1251 57),(R Z7027 u46 46),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 (R u117 Z2551 117) 121),Z3644⟩,⟨⟨Z302,Z5530,Z302,Z302⟩,⟨Z1712,(R Z7838 u46 46),Z1712,Z1712⟩,(R u117 Z2786 117),(R Z3986 u78 78)⟩,⟨⟨Z637,(R Z6138 u74 74),Z637,Z637⟩,Z1963,Z2946,(R Z4314 u91 91)⟩,⟨⟨(R Z969 u91 91),(R (R Z6592 u31 31) u47 47),(R Z969 u91 91),(R Z969 u91 91)⟩,(R Z2185 u74 74),(R (R Z3233 u31 31) u64 64),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4887 u78 78) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R (R Z7167 u46 46) u47 47) u74 74),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2666,Z3727⟩,⟨⟨(R u68 Z361 68),(R Z5718 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1808,(R u117 Z2845 117),(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u16 Z707 16),Z6226,(R u16 Z707 16),(R u16 Z707 16)⟩,Z2007,(R u121 Z2982 121),Z4414⟩,⟨⟨(R u53 Z1038 53),(R Z6650 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2233,Z3337,(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5107 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1497 u94 94),(R (R Z7392 u46 46) u47 47),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u53 Z2729 53),Z3794⟩,⟨⟨(R Z436 u74 74),Z5962,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u4 Z1838 4),(R u120 Z2903 120),Z4114⟩,⟨⟨(R Z755 u80 80),Z6394,(R Z755 u80 80),(R Z755 u80 80)⟩,Z2030,(R u124 Z3086 124),Z4598⟩,⟨⟨Z1118,(R (R Z6692 u46 46) u47 47),Z1118,Z1118⟩,(R u124 Z2278 124),Z3413,(R Z4782 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4815 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R (R Z6878 u46 46) u47 47),Z1181,Z1181⟩,(R (R Z2449 u109 109) u112 112),Z3575⟩,⟨⟨Z248,Z5406,Z248,Z248⟩,⟨Z1594,(R (R Z7783 u31 31) u46 46),Z1594,Z1594⟩,(R u53 Z2758 53),Z3881⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z6078,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,(R u117 Z1909 117),(R u121 Z2934 121),Z4258⟩,⟨⟨Z908,(R (R Z6492 u24 24) u64 64),Z908,Z908⟩,(R u121 Z2119 121),(R u57 (R u53 Z3123 53) 57),Z4706⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4867 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1279 121),(R (R Z7035 u47 47) u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2582,Z3675⟩,⟨⟨Z327,(R Z5552 u112 112),Z327,Z327⟩,⟨Z1749,(R Z7844 u46 46),Z1749,Z1749⟩,(R u53 Z2817 53),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z6154 u46 46) u74 74),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z1970,(R u57 Z2954 57),(R Z4334 u91 91)⟩,⟨⟨(R u4 Z986 4),Z6606,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2198,Z3247,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4896 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1367 u31 31),(R Z7187 u64 64),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u124 (R u120 Z2697 120) 124),Z3735⟩,⟨⟨(R u68 Z373 68),Z5788,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1816,(R u120 Z2890 120),(R Z4032 u78 78)⟩,⟨⟨Z743,Z6266,Z743,Z743⟩,Z2014,(R u57 Z3013 57),(R Z4486 u112 112)⟩,⟨⟨(R u117 Z1059 117),(R Z6662 u47 47),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2238,Z3352,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5172 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7611 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,(R u117 Z2737 117),Z3823⟩,⟨⟨Z464,(R Z5982 u24 24),Z464,Z464⟩,(R u68 Z1854 68),(R u120 Z2907 120),Z4136⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z6418,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,(R Z2055 u56 56),(R u124 Z3090 124),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z1125,(R (R Z6708 u47 47) u64 64),Z1125,Z1125⟩,(R (R Z2316 u46 46) u47 47),Z3425,(R Z4787 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4819 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1218 120),(R Z6914 u47 47),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R Z2453 u109 109),Z3595⟩,⟨⟨Z264,(R Z5462 u91 91),Z264,Z264⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7788 u31 31) u47 47),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2762 53),Z3885⟩,⟨⟨(R u68 Z581 68),(R Z6098 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1937,(R u121 Z2938 121),Z4274⟩,⟨⟨Z917,(R (R Z6522 u28 28) u47 47),Z917,Z917⟩,Z2136,Z3158,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4874 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u30 Z1305 30),(R (R Z7067 u64 64) u74 74),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2611,Z3691⟩,⟨⟨Z332,(R Z5564 u109 109),Z332,Z332⟩,Z1763,(R u53 Z2821 53),(R Z4008 u78 78)⟩,⟨⟨(R u30 (R u16 Z655 16) 30),(R (R Z6168 u64 64) u74 74),(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,Z1974,(R u124 (R u121 Z2974 121) 124),(R Z4362 u91 91)⟩,⟨⟨(R u68 Z1006 68),Z6622,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2217,Z3259,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4945 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1447,(R Z7283 u46 46),Z1447,Z1447⟩,(R u124 Z2706 124),Z3758⟩,⟨⟨(R u1 Z389 1),(R (R Z5821 u109 109) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u4 Z1825 4),(R u120 Z2894 120),(R Z4044 u78 78)⟩,⟨⟨Z747,Z6286,Z747,Z747⟩,Z2022,(R u124 (R u121 Z3027 121) 124),Z4510⟩,⟨⟨(R u117 Z1067 117),(R Z6672 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2243,Z3373,(R Z4772 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5276,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u30 Z1507 30),(R (R (R Z7656 u24 24) u31 31) u46 46),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u117 Z2741 117),Z3837⟩,⟨⟨Z514,Z6002,Z514,Z514⟩,(R u68 Z1862 68),(R u120 Z2911 120),(R Z4158 u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z6438 u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u120 Z2066 120),(R u124 Z3096 124),(R Z4648 u109 109)⟩,⟨⟨Z1129,(R (R Z6739 u31 31) u74 74),Z1129,Z1129⟩,Z2391,Z3445,(R (R Z4791 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4825 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z6931 u64 64),Z1235,Z1235⟩,(R u57 (R u53 Z2518 53) 57),Z3633⟩,⟨⟨(R Z279 u78 78),(R Z5480 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u117 Z2782 117) 120),(R Z3978 u78 78)⟩,⟨⟨Z603,(R Z6118 u74 74),Z603,Z603⟩,Z1954,(R u121 Z2942 121),Z4294⟩,⟨⟨(R Z964 u91 91),(R (R Z6532 u28 28) u64 64),(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z2159 u46 46),(R Z3207 u94 94),(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4881 u78 78) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R (R Z7141 u31 31) u46 46) u74 74),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,Z2639,Z3719⟩,⟨⟨(R u4 Z341 4),Z5575,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1789,(R u120 (R u117 Z2835 117) 120),(R Z4016 u78 78)⟩,⟨⟨(R u30 (R u16 Z666 16) 30),Z6210,(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,(R Z1998 u47 47),(R u121 Z2978 121),Z4398⟩,⟨⟨(R u68 Z1013 68),Z6634,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2223,(R u124 (R u120 Z3295 120) 124),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5081 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1485,(R (R Z7291 u47 47) u64 64),Z1485,Z1485⟩,(R u53 Z2722 53),Z3780⟩,⟨⟨(R u65 Z427 65),Z5862,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u4 Z1833 4),(R u120 Z2899 120),Z4058⟩,⟨⟨Z751,Z6370,Z751,Z751⟩,Z2026,(R u121 Z3039 121),Z4552⟩,⟨⟨Z1103,Z6682,Z1103,Z1103⟩,(R Z2268 u60 60),Z3384,(R (R Z4776 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5331,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R (R Z7682 u24 24) u46 46) u47 47),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u117 Z2745 117),Z3868⟩,⟨⟨(R Z540 u91 91),(R Z6018 u47 47),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u53 Z1874 53),(R u57 Z2921 57),Z4184⟩,⟨⟨(R u65 Z849 65),(R (R Z6450 u24 24) u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2083,(R u124 Z3100 124),(R Z4670 u112 112)⟩,⟨⟨Z1160,(R Z6770 u31 31),Z1160,Z1160⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3471,(R Z4797 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1178,(R (R Z6853 u31 31) u47 47),Z1178,Z1178⟩,Z2446,Z3543⟩,⟨⟨(R u65 Z219 65),Z5381,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1519 30),(R (R (R Z7727 u28 28) u46 46) u47 47),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u117 Z2751 117),Z3877⟩,⟨⟨(R u4 Z548 4),Z6050,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u117 Z1900 117),(R u121 Z2931 121),Z4250⟩,⟨⟨Z885,(R (R Z6478 u24 24) u46 46),Z885,Z885⟩,(R u57 Z2102 57),(R u57 (R u53 Z3110 53) 57),Z4692⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4857 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1268 121),(R Z7028 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2560,Z3647⟩,⟨⟨Z303,(R Z5535 u112 112),Z303,Z303⟩,⟨Z1729,(R (R Z7839 u46 46) u64 64),Z1729,Z1729⟩,(R u117 Z2787 117),(R Z3987 u78 78)⟩,⟨⟨Z639,(R Z6142 u74 74),Z639,Z639⟩,Z1965,(R u57 Z2951 57),(R Z4322 u91 91)⟩,⟨⟨Z970,(R Z6594 u31 31),Z970,Z970⟩,(R Z2186 u74 74),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z4743 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4888 u78 78) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R (R Z7169 u46 46) u64 64) u74 74),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2670,Z3729⟩,⟨⟨(R u68 Z366 68),(R Z5736 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1813,(R u117 Z2846 117),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u16 Z710 16),(R Z6232 u64 64),(R u16 Z710 16),(R u16 Z710 16)⟩,Z2008,(R u57 Z3010 57),Z4416⟩,⟨⟨(R u117 Z1053 117),(R Z6652 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2234,Z3339,(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5108 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1498 u94 94),(R (R Z7394 u46 46) u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u53 Z2731 53),Z3803⟩,⟨⟨Z459,Z5966,Z459,Z459⟩,(R u68 Z1848 68),(R u120 Z2904 120),Z4126⟩,⟨⟨(R Z756 u80 80),(R Z6400 u64 64),(R Z756 u80 80),(R Z756 u80 80)⟩,Z2032,(R u124 Z3087 124),Z4614⟩,⟨⟨Z1121,(R Z6694 u46 46),Z1121,Z1121⟩,(R u124 Z2282 124),Z3417,(R Z4783 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4816 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1211,(R (R Z6880 u46 46) u64 64),Z1211,Z1211⟩,(R (R Z2450 u109 109) u112 112),Z3577⟩,⟨⟨Z249,Z5407,Z249,Z249⟩,⟨Z1595,(R (R Z7784 u31 31) u47 47),Z1595,Z1595⟩,(R u53 Z2759 53),Z3882⟩,⟨⟨(R u4 Z561 4),(R Z6086 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u117 Z1913 117),(R u121 Z2935 121),Z4260⟩,⟨⟨Z911,(R Z6502 u28 28),Z911,Z911⟩,(R u121 Z2123 121),(R u121 (R u117 Z3136 117) 121),Z4708⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4869 u78 78) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1280 121),(R (R Z7059 u31 31) u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2585,Z3684⟩,⟨⟨Z328,Z5553,Z328,Z328⟩,⟨Z1755,(R (R Z7845 u46 46) u64 64),Z1755,Z1755⟩,(R u53 Z2818 53),(R Z3994 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z6158 u47 47) u74 74),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1971,(R u57 Z2955 57),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨(R u68 Z999 68),Z6610,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2210 u47 47),Z3256,(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4897 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u124 Z1435 124),(R (R Z7234 u24 24) u46 46),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u120 Z2698 120),Z3737⟩,⟨⟨(R u68 Z379 68),(R Z5800 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1817,(R u120 Z2891 120),(R Z4041 u78 78)⟩,⟨⟨Z744,Z6270,Z744,Z744⟩,Z2016,(R u57 Z3014 57),Z4490⟩,⟨⟨(R u117 Z1062 117),(R Z6664 u47 47),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2239,Z3353,(R Z4768 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5176 u112 112),Z175,Z175⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z7623 u46 46),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,(R u117 Z2738 117),Z3830⟩,⟨⟨Z466,(R Z5986 u28 28),Z466,Z466⟩,(R u68 Z1857 68),(R u120 Z2908 120),Z4146⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z6422,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,(R Z2056 u56 56),(R u124 Z3091 124),(R Z4626 u109 109)⟩,⟨⟨(R Z1126 u94 94),(R Z6710 u64 64),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2318 u46 46) u47 47),Z3427,(R Z4788 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4820 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1221 120),(R Z6916 u64 64),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R u16 Z2472 16),Z3596⟩,⟨⟨Z270,(R Z5472 u91 91),Z270,Z270⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7790 u31 31) u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2763 53),Z3886⟩,⟨⟨(R u68 Z592 68),(R Z6100 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1945 u46 46),(R u121 Z2939 121),(R Z4282 u109 109)⟩,⟨⟨Z922,(R (R Z6524 u28 28) u47 47),Z922,Z922⟩,Z2151,(R (R Z3179 u46 46) u64 64),(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4875 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1312 u28 28),(R (R Z7094 u64 64) u74 74),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2623,Z3696⟩,⟨⟨Z334,(R Z5565 u109 109),Z334,Z334⟩,Z1765,(R u53 Z2822 53),(R Z4011 u78 78)⟩,⟨⟨(R u30 Z658 30),Z6170,(R u30 Z658 30),(R u30 Z658 30)⟩,Z1976,(R u124 (R u121 Z2975 121) 124),(R Z4366 u91 91)⟩,⟨⟨(R u68 Z1008 68),(R Z6626 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2220,Z3263,(R (R Z4753 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4977,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1453 30),(R Z7284 u47 47),(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R u124 (R u120 Z2709 120) 124),Z3762⟩,⟨⟨(R u1 Z392 1),(R (R Z5822 u109 109) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u4 Z1827 4),(R u120 Z2895 120),(R Z4046 u78 78)⟩,⟨⟨Z748,Z6350,Z748,Z748⟩,Z2023,(R u124 (R u121 Z3028 121) 124),Z4520⟩,⟨⟨(R u117 Z1069 117),(R Z6674 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2264,Z3375,(R Z4773 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5284,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u30 Z1509 30),(R (R Z7669 u24 24) u46 46),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u117 Z2742 117),Z3854⟩,⟨⟨Z515,Z6006,Z515,Z515⟩,(R u68 Z1863 68),(R u57 Z2914 57),Z4166⟩,⟨⟨(R u65 Z840 65),Z6442,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u120 Z2068 120),(R u124 Z3097 124),(R Z4666 u112 112)⟩,⟨⟨(R (R Z1151 u24 24) u31 31),(R (R Z6744 u46 46) u74 74),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,(R (R Z2395 u109 109) u112 112),Z3446,(R (R Z4792 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4842 u78 78) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1239 57),(R (R Z6978 u24 24) u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 (R u117 Z2538 117) 121),Z3637⟩,⟨⟨(R Z280 u78 78),(R (R Z5493 u91 91) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z7829 u46 46) u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u117 Z2783 117) 120),(R Z3982 u78 78)⟩,⟨⟨Z609,(R (R Z6122 u24 24) u74 74),Z609,Z609⟩,Z1955,(R u121 Z2943 121),Z4306⟩,⟨⟨Z966,(R Z6570 u31 31),Z966,Z966⟩,Z2167,(R Z3209 u94 94),(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4882 u78 78) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1336 u94 94),(R (R (R Z7142 u31 31) u47 47) u74 74),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2660,Z3722⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z5586,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,Z1790,(R u120 (R u117 Z2836 117) 120),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R u30 Z669 30),Z6214,(R u30 Z669 30),(R u30 Z669 30)⟩,(R Z2001 u47 47),(R u121 Z2979 121),Z4400⟩,⟨⟨(R u68 Z1015 68),(R Z6638 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2224,(R u124 (R u120 Z3301 120) 124),(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5087,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1487,(R (R Z7339 u24 24) u46 46),Z1487,Z1487⟩,(R u53 Z2724 53),Z3787⟩,⟨⟨(R u65 Z428 65),Z5868,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u4 Z1834 4),(R u120 Z2900 120),(R Z4062 u91 91)⟩,⟨⟨(R Z752 u80 80),Z6374,(R Z752 u80 80),(R Z752 u80 80)⟩,Z2027,(R u124 Z3083 124),(R Z4558 u109 109)⟩,⟨⟨Z1105,(R Z6686 u64 64),Z1105,Z1105⟩,Z2270,Z3385,(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5332 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R (R Z7686 u24 24) u47 47) u64 64),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,(R u117 Z2747 117),Z3873⟩,⟨⟨Z541,Z6022,Z541,Z541⟩,(R u53 Z1879 53),(R u57 Z2926 57),Z4190⟩,⟨⟨(R u65 Z851 65),(R (R Z6460 u24 24) u31 31),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 Z2086 57),(R u124 Z3101 124),(R Z4672 u112 112)⟩,⟨⟨Z1161,(R Z6775 u46 46),Z1161,Z1161⟩,(R (R Z2399 u78 78) u109 109),Z3475,(R Z4798 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17931 ok17931)
