import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s14217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1022425977399590938) (lf 90117) (lf 90117)) (lf 1107989974287270038) (lf 9445818464107210014928) (lf 16912449564)) (node (node (lf 9961593089371192508422) (lf 127558584336488) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 126457260597382) (lf 1720444884832141374) (lf 1080959576537169966)) (node (node (lf 15944730714125) (lf 7969885240535582031904) (lf 15944730714125) (lf 15944730714125)) (lf 12618104419557713788998) (lf 3375437) (lf 1080976069211586636)) (node (lf 1400875) (lf 1080992019110232232) (lf 12080685108) (lf 1080989263351119972))) (node (node (node (lf 1155205) (lf 140752723378208) (lf 1155205) (lf 1155205)) (lf 103916399583387) (lf 2023669) (lf 639020)) (node (node (lf 10805715085) (lf 1153018271025725452) (lf 10805715085) (lf 10805715085)) (lf 15638012101) (lf 3293449) (lf 1080962874132316212)) (node (node (lf 1269903) (lf 140750106263600) (lf 1269903) (lf 1269903)) (lf 2105565) (lf 3440987) (lf 8456454222)) (node (lf 91277957943850287122137102) (lf 1958091) (lf 1089662) (lf 1022407284762116108))) (node (node (node (lf 79791760605869320014184452) (lf 1022424879364341808) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1564859) (lf 7852564533) (lf 16107044908)) (node (node (lf 46732801187861) (lf 990876590349172756) (lf 46732801187861) (lf 46732801187861)) (lf 121510062301381) (lf 3522845) (lf 1135009369000951866)) (node (lf 8412526037914533249156) (lf 827491) (lf 3285391) (lf 737364)) (node (lf 7583703085) (lf 16175177957) (lf 112155823800348) (lf 1022413881966198798))) (node (node (node (lf 10403029131) (lf 127558584074344) (lf 10403029131) (lf 10403029131)) (lf 14161600707) (lf 1711436586065756268) (lf 11677581358)) (node (node (lf 3825410069) (lf 990879889286758426) (lf 3825410069) (lf 3825410069)) (lf 62127843434513) (lf 3457327) (lf 112156226519116)) (node (lf 3288670245) (lf 9076870068535266394278) (lf 3416479) (lf 15435874390)) (node (lf 11363716797751741415444) (lf 16040911023) (lf 6040502300) (lf 1044959918052671508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1044959918455324698) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1515577) (lf 9445818464106941382832) (lf 95665967710252)) (node (node (lf 1140973581) (lf 7305577262904345001996) (lf 1140973581) (lf 1140973581)) (lf 7047028807) (lf 17249042672) (lf 918833285265195060)) (node (node (lf 1279038238836817932) (lf 1044956070567280672) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1549287205854838808) (lf 3457359) (lf 6040485966)) (node (lf 3959775243) (lf 892971) (lf 1089620) (lf 138553901154406))) (node (node (node (lf 122887) (lf 124807187562532) (lf 122887) (lf 122887)) (lf 9224227823600260169882) (lf 2007219) (lf 688172)) (node (node (lf 1204243) (lf 990896381021896716) (lf 1204243) (lf 1204243)) (lf 5302231115) (lf 3162383) (lf 12080332852)) (node (node (lf 1297054836503805968) (lf 140750106329144) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1777825) (lf 3318163) (lf 16107044942)) (node (lf 131403519221927) (lf 1663147) (lf 360476) (lf 124807187365900))) (node (node (node (lf 1187973) (lf 140749300326448) (lf 1187973) (lf 1187973)) (lf 4228325409) (lf 16443547829) (lf 138546921832492)) (node (node (lf 810731505810817156) (lf 846766899831537684) (lf 810731505810817156) (lf 810731505810817156)) (lf 8707854109071898132676) (lf 3277089) (lf 126456320278586)) (node (lf 88859811084653856798556166) (lf 1859779) (lf 3482023) (lf 126452293746772)) (node (lf 131953274978448) (lf 16980484301) (lf 5637783580) (lf 124809334865934))) (node (node (node (lf 13624369291) (lf 1022431477910601798) (lf 13624369291) (lf 13624369291)) (lf 125907840311491) (lf 141304224719037) (lf 95663552102446)) (node (node (lf 5973155865) (lf 140750106083354) (lf 5973155865) (lf 5973155865)) (lf 12396716465226405969936) (lf 3391803) (lf 1035940071327055948)) (node (lf 7046832169) (lf 57731273498665) (lf 3359103) (lf 1032278)) (node (lf 134702859493557) (lf 62129722695761) (lf 704540) (lf 1022407285433204758)))) (node (node (node (node (lf 1335443) (lf 1022413883174158368) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 958547) (lf 12482723884)) (node (node (lf 2214731789) (lf 1153006176397639692) (lf 2214731789) (lf 2214731789)) (lf 5973352521) (lf 3449251) (lf 98961684283444)) (node (node (lf 10805764239) (lf 1153035864822644772) (lf 10805764239) (lf 10805764239)) (lf 1558312547387064346) (lf 3342673) (lf 6040502350)) (node (lf 26941055082509) (lf 811051) (lf 1089626) (lf 16107159664))) (node (node (node (lf 1171591) (lf 1044959919126413348) (lf 1171591) (lf 1171591)) (lf 16912982202) (lf 1859795) (lf 8456421420)) (node (node (lf 10403094675) (lf 1044956069225103372) (lf 10403094675) (lf 10403094675)) (lf 13758980235) (lf 3195157) (lf 131953475846196)) (node (node (lf 11208532131) (lf 8560181070686570725444) (lf 11208532131) (lf 11208532131)) (lf 14832836817) (lf 3457381) (lf 138546921832526)) (node (lf 8781442908838841073806) (lf 7584194637) (lf 1026919677798285340) (lf 1022435872064864268))) (node (node (node (lf 1384601) (lf 1022435875017654328) (lf 1384601) (lf 1384601)) (lf 175926021652512) (lf 2023655) (lf 9297996778346138517550)) (node (node (lf 10256777027746147745798) (lf 1153018271562596372) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8707854107422429315212) (lf 3260711) (lf 1135009369135480890)) (node (lf 127005338427555) (lf 107598678076771388835266596) (lf 3424627) (lf 1032276)) (node (lf 12550840499) (lf 7584210991) (lf 5772050460) (lf 1022405086275698708))) (node (node (node (lf 81000833945388945089052676) (lf 140752723689542) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1026932878448541828) (lf 139104127525053) (lf 95663552118830)) (node (node (lf 14564139161) (lf 990888685782564896) (lf 14564139161) (lf 14564139161)) (lf 1080978823225868432) (lf 3522875) (lf 112158642487372)) (node (lf 12416524455) (lf 13282128667113555558440) (lf 3473791) (lf 125352782102618)) (node (lf 9002857885867424759972) (lf 13577312605488510795824) (lf 737308) (lf 1022435872735952918)))) (node (node (node (node (lf 106501) (lf 1022431475360464928) (lf 106501) (lf 106501)) (lf 11585104749883086422042) (lf 974899) (lf 5637783596)) (node (node (lf 5436088337) (lf 1153009474932572172) (lf 5436088337) (lf 5436088337)) (lf 14027399367) (lf 3178761) (lf 12080234548)) (node (node (lf 1319055) (lf 855787294433984550) (lf 1319055) (lf 1319055)) (lf 16980353229) (lf 3178841) (lf 138546787303502)) (node (lf 11068532857727317475340) (lf 1941731) (lf 1080990363466727526) (lf 1022398488668962828))) (node (node (node (lf 139271) (lf 1044959919260631078) (lf 139271) (lf 139271)) (lf 8523341883) (lf 8389566565) (lf 1080989262411497516)) (node (node (lf 12013756563) (lf 1153009475066789902) (lf 12013756563) (lf 12013756563)) (lf 44535388872717) (lf 3326231) (lf 12482887738)) (node (lf 88255274414891845003001860) (lf 14564335777) (lf 3359083) (lf 704596)) (node (lf 1450033) (lf 7315693613) (lf 102260219002908) (lf 1022398488803180558))) (node (node (node (lf 1006739467) (lf 124807724630084) (lf 1006739467) (lf 1006739467)) (lf 13356277955) (lf 1007675) (lf 95663149400110)) (node (node (lf 2214797335) (lf 990896381558767636) (lf 2214797335) (lf 2214797335)) (lf 12322920480632667160590) (lf 3440941) (lf 1080976068271784012)) (node (lf 2751782949) (lf 57731273252903) (lf 3187075) (lf 8456454230)) (node (lf 12550824083) (lf 8523735087) (lf 131948912214044) (lf 1022425976996937748))) (node (node (node (lf 112159649513604) (lf 140752723771472) (lf 112159649513604) (lf 112159649513604)) (lf 98531217785703672605851654) (lf 9445872513899808129212) (lf 11677679662)) (node (node (lf 12550627475) (lf 140750106132512) (lf 12550627475) (lf 12550627475)) (lf 14161559698) (lf 3522881) (lf 8855473095452583051340)) (node (lf 15637749925) (lf 1080992019110461640) (lf 1089564) (lf 16912449626)) (node (lf 12416508055) (lf 132507057660081) (lf 1080990361923141660) (lf 1022407285701640218))))) (node (node (node (node (node (lf 90119) (lf 1022431474957811738) (lf 90119) (lf 90119)) (lf 1107986675349635222) (lf 9445818464107210014896) (lf 1032220)) (node (node (lf 11745239183) (lf 17181728988) (lf 11745239183) (lf 11745239183)) (lf 126457193447558) (lf 1720444884832075838) (lf 138550143057966)) (node (node (lf 18143888187405) (lf 7969930276531855818784) (lf 18143888187405) (lf 18143888187405)) (lf 12618104419557713788950) (lf 3440973) (lf 13691240524)) (node (lf 3154485291) (lf 1080992018976014504) (lf 12483338298) (lf 138553766936676))) (node (node (node (lf 1220741) (lf 1022408385884373028) (lf 1220741) (lf 1220741)) (lf 9224227824150620029098) (lf 2056437) (lf 138546787237932)) (node (node (lf 11879456909) (lf 990893082486964236) (lf 11879456909) (lf 11879456909)) (lf 15638077641) (lf 3326217) (lf 12080300084)) (node (node (lf 1237135) (lf 990896383437815856) (lf 1237135) (lf 1237135)) (lf 1810593) (lf 3473755) (lf 15301640270)) (node (lf 97318524510351) (lf 1958059) (lf 5637505052) (lf 1022408384273760268))) (node (node (node (lf 1187975) (lf 1022431476434206768) (lf 1187975) (lf 1187975)) (lf 12819325103) (lf 7852433461) (lf 131949851967532)) (node (node (lf 83417800140907063963435012) (lf 1153006176934510612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 114912724033677) (lf 3178785) (lf 12482986042)) (node (lf 1026919682161262724) (lf 843875) (lf 3375473) (lf 8456454228)) (node (lf 97318457376912) (lf 16980517101) (lf 112155958018076) (lf 1022425976594284558))) (node (node (node (lf 11476770955) (lf 17181728956) (lf 11476770955) (lf 11476770955)) (lf 14161633475) (lf 208915598884980) (lf 1135002771931119662)) (node (node (lf 5972893717) (lf 1153009475872096282) (lf 5972893717) (lf 5972893717)) (lf 12396576851988690042896) (lf 3424565) (lf 13690896460)) (node (lf 3825541157) (lf 9076870067985174806694) (lf 3473789) (lf 1135033558256894038)) (node (lf 101716973740197) (lf 131957436235950) (lf 125351037157404) (lf 140752723279892)))) (node (node (node (node (lf 1204363) (lf 140752723329050) (lf 1204363) (lf 1204363)) (lf 1405154423310975000) (lf 9445818463007429755056) (lf 98961281417260)) (node (node (lf 2214731791) (lf 990873291277369356) (lf 2214731791) (lf 2214731791)) (lf 5436416069) (lf 3195139) (lf 918833285802065972)) (node (node (lf 10805797015) (lf 1153049058693939232) (lf 10805797015) (lf 10805797015)) (lf 1549287205720621080) (lf 3178833) (lf 131948912214094)) (node (lf 12550791339) (lf 909411) (lf 8456404997) (lf 15436071014))) (node (node (node (lf 188423) (lf 1022425978070679588) (lf 188423) (lf 188423)) (lf 139100906021045) (lf 2023651) (lf 8456405036)) (node (node (lf 1543675923) (lf 1153025967607234572) (lf 1543675923) (lf 1543675923)) (lf 6107537483) (lf 3244303) (lf 98964502954036)) (node (node (lf 1319065) (lf 990896383974686776) (lf 1319065) (lf 1319065)) (lf 2105553) (lf 3514795) (lf 131949851967566)) (node (lf 105015240155279) (lf 9224444023323630321834) (lf 11677319196) (lf 1022424876948422668))) (node (node (node (lf 1253521) (lf 140752723509296) (lf 1253521) (lf 1253521)) (lf 4228259873) (lf 8523800679) (lf 810743596478529582)) (node (node (lf 98966046916740) (lf 990882087907393556) (lf 98966046916740) (lf 98966046916740)) (lf 8117504253868195217548) (lf 3178789) (lf 131953878499386)) (node (lf 10847144904496058220550) (lf 1859747) (lf 3506545) (lf 16107044948)) (node (lf 1466419) (lf 7584211047) (lf 5772001308) (lf 1044959917650018318))) (node (node (node (lf 7453250302387237781643) (lf 1022435875957178438) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 918844288368394372) (lf 141304224653501) (lf 1080959575597416494)) (node (node (lf 10268893333) (lf 1153035864151556122) (lf 10268893333) (lf 10268893333)) (lf 16174948557) (lf 3440955) (lf 13690912844)) (node (lf 7046897705) (lf 62129454243881) (lf 3383707) (lf 138546921832534)) (node (lf 101716973625493) (lf 62129454063665) (lf 138546787303452) (lf 1022408384944848918)))) (node (node (node (node (lf 1597587) (lf 1022418281220735008) (lf 1597587) (lf 1597587)) (lf 11585104751532957909034) (lf 958515) (lf 112155421147180)) (node (node (lf 3288473613) (lf 6493974566855176880140) (lf 3288473613) (lf 3288473613)) (lf 7047094345) (lf 3514795) (lf 98961818501172)) (node (node (lf 12819112087) (lf 6789194543922755797030) (lf 12819112087) (lf 12819112087)) (lf 1558312547386998810) (lf 3424597) (lf 126450683002958)) (node (lf 11068532859376786292772) (lf 614443) (lf 1035953267681312868) (lf 1135039055949430896))) (node (node (node (lf 1237127) (lf 140752723410980) (lf 1237127) (lf 1237127)) (lf 16912982196) (lf 1859763) (lf 131948912263212)) (node (node (lf 14161191059) (lf 1153049057351761932) (lf 14161191059) (lf 14161191059)) (lf 112163810721930) (lf 3162391) (lf 1080962875072053300)) (node (lf 8338730055520019054755) (lf 17248788689) (lf 3457383) (lf 6040502356)) (node (lf 8781505959783715651726) (lf 7584194605) (lf 1035926877187244060) (lf 124809334849548))) (node (node (node (lf 1646745) (lf 124809335210040) (lf 1646745) (lf 1646745)) (lf 175926021586976) (lf 1024123) (lf 918829986730311726)) (node (node (lf 1237139) (lf 990893083023835156) (lf 1237139) (lf 1237139)) (lf 8707854109071898083468) (lf 3309863) (lf 112155823816780)) (node (lf 15503581351) (lf 9003074085041039229124) (lf 3539315) (lf 138546921832532)) (node (lf 1532083) (lf 8523735143) (lf 6040485916) (lf 1022407285298987028))) (node (node (node (lf 81000834017453136398098436) (lf 1022435876628267088) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 1026932878649892996) (lf 9445872513900345131228) (lf 11677646894)) (node (node (lf 1269787) (lf 1153018272367902752) (lf 1269787) (lf 1269787)) (lf 5839167571) (lf 3350935) (lf 8855464088253328293964)) (node (lf 15637749927) (lf 13282160193960214593576) (lf 3506559) (lf 15435874394)) (node (lf 9002857885867424759956) (lf 132507192074417) (lf 138546787336220) (lf 124809334931478)))) (node (node (node (node (lf 172037) (lf 1022435873407041568) (lf 172037) (lf 172037)) (lf 94905178124557991190806554) (lf 811059) (lf 5772001324)) (node (node (lf 5436219409) (lf 7231862344203410636812) (lf 5436219409) (lf 5436219409)) (lf 15638012103) (lf 3211529) (lf 98964502855732)) (node (node (lf 10403111055) (lf 990893084902883376) (lf 10403111055) (lf 10403111055)) (lf 16913244364) (lf 3277145) (lf 8456421454)) (node (lf 1433647) (lf 1941707) (lf 16107217008) (lf 1022399588180606988))) (node (node (node (lf 204817) (lf 140752723427366) (lf 204817) (lf 204817)) (lf 8523341871) (lf 8389566549) (lf 15301640236)) (node (node (lf 14161240211) (lf 1153012773601722382) (lf 14161240211) (lf 14161240211)) (lf 12249124497688531386436) (lf 3375389) (lf 1135009369000886330)) (node (lf 125905424130211) (lf 17248755873) (lf 3391851) (lf 138546787303508)) (node (lf 3288719405) (lf 8389501005) (lf 102260353220636) (lf 1022399588314824718))) (node (node (node (lf 1812045835) (lf 124808529936464) (lf 1812045835) (lf 1812045835)) (lf 13624713411) (lf 2072827) (lf 95663283617838)) (node (node (lf 3825410071) (lf 990906277163565076) (lf 3825410071) (lf 3825410071)) (lf 1712209) (lf 3457325) (lf 13690847308)) (node (lf 3288670247) (lf 108203214782563847118798918) (lf 3219847) (lf 1035953265466703958)) (node (lf 1482805) (lf 7449731119) (lf 688156) (lf 1022431474555158548))) (node (node (node (lf 112159850864772) (lf 124809335472216) (lf 112159850864772) (lf 112159850864772)) (lf 98531217821732469624815622) (lf 9335178535360133824700) (lf 95665968070702)) (node (node (lf 12550627467) (lf 990896382364074016) (lf 12550627467) (lf 12550627467)) (lf 48933972254741) (lf 3547567) (lf 126457528238156)) (node (lf 12416589993) (lf 1080992019110461608) (lf 360453) (lf 1032282)) (node (lf 12819161239) (lf 141303419314353) (lf 15435874332) (lf 1022413882771505178))))) (node (node (node (node (node (lf 155659) (lf 1022435873004388378) (lf 155659) (lf 155659)) (lf 1107989974287171734) (lf 8892402629997261095088) (lf 95663551791148)) (node (node (lf 783705509597364358) (lf 140753059471464) (lf 783705509597364358) (lf 783705509597364358)) (lf 5436416071) (lf 14093884496544902529086) (lf 11677974574)) (node (node (lf 1279039888305635348) (lf 990906277968871456) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 12618104419007622332438) (lf 3457357) (lf 1135019264740130892)) (node (lf 3959791659) (lf 909421) (lf 13690830855) (lf 15301853284))) (node (node (node (lf 1351813) (lf 1022413883442593828) (lf 1351813) (lf 1351813)) (lf 9224227824150620029082) (lf 2007267) (lf 8456355884)) (node (node (lf 14026940557) (lf 120958896668684) (lf 14026940557) (lf 14026940557)) (lf 15638143177) (lf 3195149) (lf 98964502921268)) (node (node (lf 1564815) (lf 1153035865627951152) (lf 1564815) (lf 1564815)) (lf 1777873) (lf 3490139) (lf 15435874382)) (node (lf 105015240155303) (lf 1859787) (lf 5771722780) (lf 1022413881831981068))) (node (node (node (lf 1384583) (lf 124809335144496) (lf 1384583) (lf 1384583)) (lf 1564847) (lf 16980549861) (lf 16912449580)) (node (node (lf 83418980840616371656237060) (lf 990879888884105236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 121510062301325) (lf 3211553) (lf 1135009369000984634)) (node (lf 1026919682362613892) (lf 1876195) (lf 3408241) (lf 15301640276)) (node (lf 131953275027624) (lf 16175177933) (lf 1080976068271767580) (lf 1022431474152505358))) (node (node (node (lf 13624254603) (lf 124809335308356) (lf 13624254603) (lf 13624254603)) (lf 1613893) (lf 208915598884972) (lf 95665967972398)) (node (node (lf 3825475609) (lf 990888685379911706) (lf 3825475609) (lf 3825475609)) (lf 101553901283135817486237712) (lf 3277113) (lf 112158642438220)) (node (lf 7046766629) (lf 1908841) (lf 3506557) (lf 16107044950)) (node (lf 103916265447589) (lf 1974385) (lf 126450683002908) (lf 1022401787874983958)))) (node (node (node (node (lf 1335435) (lf 1022407286104293408) (lf 1335435) (lf 1335435)) (lf 12416622761) (lf 974965) (lf 98962086723628)) (node (node (lf 3288473615) (lf 1153002877862707212) (lf 3288473615) (lf 3288473615)) (lf 5973286981) (lf 3326211) (lf 918833286070501428)) (node (node (lf 12819112091) (lf 990888686051000356) (lf 12819112091) (lf 12819112091)) (lf 14564262040) (lf 3244369) (lf 688206)) (node (lf 12550758563) (lf 909387) (lf 131950455947350) (lf 1135033558391292006))) (node (node (node (lf 319495) (lf 1022435873675477028) (lf 319495) (lf 319495)) (lf 12685099188) (lf 2023603) (lf 6040502316)) (node (node (lf 1812127763) (lf 990906276626694156) (lf 1812127763) (lf 1812127763)) (lf 6107553867) (lf 3260687) (lf 125356405981236)) (node (node (lf 1319057) (lf 120959031279678) (lf 1319057) (lf 1319057)) (lf 1712289) (lf 3391845) (lf 16912449614)) (node (lf 7010555477762724118670) (lf 7584194661) (lf 918833285130780700) (lf 1022425976460066828))) (node (node (node (lf 1384593) (lf 1022425979412856888) (lf 1384593) (lf 1384593)) (lf 3825606689) (lf 8523800663) (lf 810743598894448686)) (node (node (lf 98966248267908) (lf 1153011674492731412) (lf 98966248267908) (lf 98966248267908)) (lf 8707800064226900869260) (lf 3162407) (lf 138550948364346)) (node (lf 11745435815) (lf 57731139018789) (lf 3539313) (lf 131949851967572)) (node (lf 3959857203) (lf 8523751535) (lf 6040436764) (lf 140752723230734))) (node (node (node (lf 1155085) (lf 124809335324742) (lf 1155085) (lf 1155085)) (lf 8412634141899923931268) (lf 141304224522429) (lf 11677630510)) (node (node (lf 10805780629) (lf 1153049058291286042) (lf 10805780629) (lf 10805780629)) (lf 132505178579089) (lf 3473723) (lf 112158642454604)) (node (lf 11342766245) (lf 62129454227529) (lf 3408255) (lf 1035953265466703962)) (node (lf 134702591025317) (lf 13577312605488510992464) (lf 8456421404) (lf 1022425977131155478)))) (node (node (node (node (lf 1597603) (lf 124807187529760) (lf 1597603) (lf 1597603)) (lf 11585104751532957909018) (lf 974947) (lf 112156226453548)) (node (node (lf 5435957261) (lf 7674566187574735667212) (lf 5435957261) (lf 5435957261)) (lf 7047159881) (lf 3547567) (lf 98962086936628)) (node (node (lf 1319063) (lf 8560081975002093977638) (lf 1319063) (lf 1319063)) (lf 12765696388194831515674) (lf 3473749) (lf 131948912230478)) (node (lf 90673421184014633310388236) (lf 109412288176133264657432618) (lf 1080989263955099748) (lf 16912466044))) (node (node (node (lf 1368199) (lf 1022425978204897318) (lf 1368199) (lf 1368199)) (lf 1564735) (lf 9224480056518695862450) (lf 737324)) (node (node (lf 10403111059) (lf 5903633721598635327502) (lf 10403111059) (lf 10403111059)) (lf 1679437) (lf 3227927) (lf 12080627764)) (node (lf 1351717) (lf 14832771233) (lf 3309929) (lf 125351037157460)) (node (lf 8781505959783715618958) (lf 8389501029) (lf 12080021532) (lf 1044959917515800588))) (node (node (node (lf 1646761) (lf 1044959920468590648) (lf 1646761) (lf 1646761)) (lf 175925618933792) (lf 1040507) (lf 918829987535618094)) (node (node (lf 1253401) (lf 120958896734228) (lf 1253401) (lf 1253401)) (lf 44535523106831) (lf 3375405) (lf 112155958034508)) (node (lf 8486285992611741450374) (lf 9003074085041039229092) (lf 3252619) (lf 131948912263254)) (node (lf 1466515) (lf 7449927759) (lf 125351037141020) (lf 1022418280415428628))) (node (node (node (lf 79174300680324) (lf 124809335406672) (lf 79174300680324) (lf 79174300680324)) (lf 56630687948871) (lf 9445872513900345131196) (lf 1135002771931185198)) (node (node (lf 50031738724379) (lf 990893083829141536) (lf 50031738724379) (lf 50031738724379)) (lf 6107603027) (lf 3375425) (lf 125358016593996)) (node (lf 11879653541) (lf 132506789404901) (lf 3539327) (lf 16107044954)) (node (lf 9002839869819446395028) (lf 132507191877809) (lf 8456454172) (lf 1044959918186889238)))) (node (node (node (node (lf 303109) (lf 124809335013408) (lf 303109) (lf 303109)) (lf 105016045559963) (lf 679987) (lf 6040436780)) (node (node (lf 9731956877) (lf 7674638245168773726220) (lf 9731956877) (lf 9731956877)) (lf 14027399365) (lf 3227913) (lf 98962086985780)) (node (node (lf 1269911) (lf 8560118009296671146032) (lf 1269911) (lf 1269911)) (lf 1810649) (lf 3359067) (lf 131948912263246)) (node (lf 91277957943850287122169894) (lf 1941675) (lf 16107233392) (lf 1022401787203895308))) (node (node (node (lf 335889) (lf 1022418282294476848) (lf 335889) (lf 335889)) (lf 69823216705583) (lf 8389566517) (lf 1080990361923141676)) (node (node (lf 7748434236364146507923) (lf 1153022669206519822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12249124497688531386380) (lf 3440925) (lf 12482936890)) (node (lf 810740302977712260) (lf 17248690337) (lf 3457387) (lf 8456421460)) (node (lf 62125695688749) (lf 8389500973) (lf 1080966172666970140) (lf 1022405085873045518))) (node (node (node (lf 1812062219) (lf 124809066807384) (lf 1812062219) (lf 1812062219)) (lf 14161584323) (lf 2056379) (lf 95663552053294)) (node (node (lf 5972893719) (lf 1044956069761974292) (lf 5972893719) (lf 5972893719)) (lf 62127843434573) (lf 3506477) (lf 112158642389068)) (node (lf 3825541159) (lf 108203214782563297027211302) (lf 3375485) (lf 15301640278)) (node (lf 31339638464533) (lf 16175194343) (lf 138546787287068) (lf 1022435872601735188))) (node (node (node (lf 43433863553039) (lf 1044959922616074328) (lf 43433863553039) (lf 43433863553039)) (lf 109964519030918) (lf 1720444884832141422) (lf 125356003328046)) (node (node (lf 18143888236565) (lf 990899680899006496) (lf 18143888236565) (lf 18143888236565)) (lf 12544308434414017740820) (lf 3162439) (lf 1035940072937799756)) (node (lf 15637815465) (lf 8855486620552901755048) (lf 1089580) (lf 138546921832538)) (node (lf 855785096216887446) (lf 132506789224625) (lf 16107044892) (lf 1022418280818081818))))) (node (node (node (node (node (lf 548875) (lf 124809334964250) (lf 548875) (lf 548875)) (lf 1107989973884518550) (lf 9445818464107209818288) (lf 11677319212)) (node (node (lf 1187857) (lf 5903624713299868942348) (lf 1187857) (lf 1187857)) (lf 5973286983) (lf 17249050865) (lf 1135002772065714222)) (node (node (lf 1279039888305635340) (lf 1153035864554209312) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 12691760790363645214744) (lf 3490125) (lf 5772050510)) (node (lf 3959808043) (lf 893003) (lf 1089614) (lf 1135032458879664228))) (node (node (node (lf 1613957) (lf 1022418281489170468) (lf 1613957) (lf 1613957)) (lf 9224218816401005428890) (lf 2007251) (lf 6040485932)) (node (node (lf 14027202705) (lf 140750105968652) (lf 14027202705) (lf 14027202705)) (lf 1663051) (lf 3244301) (lf 1080962874132348980)) (node (node (lf 855771900466610318) (lf 140752253747248) (lf 855771900466610318) (lf 855771900466610318)) (lf 2105561) (lf 3539291) (lf 1135033558256894030)) (node (lf 97318524477583) (lf 1859755) (lf 131948911886364) (lf 1022418279878557708))) (node (node (node (lf 1646727) (lf 1044959919931719728) (lf 1646727) (lf 1646727)) (lf 4228325425) (lf 16980549813) (lf 1032236)) (node (node (lf 83572884127876) (lf 1153009475469443092) (lf 83572884127876) (lf 83572884127876)) (lf 121509793800333) (lf 3244321) (lf 125356808634426)) (node (lf 10846892702916925472774) (lf 1892579) (lf 3457393) (lf 15435874388)) (node (lf 131953275027600) (lf 16980484325) (lf 13690830876) (lf 1022435872199081998))) (node (node (node (lf 10403045515) (lf 140752723673156) (lf 10403045515) (lf 10403045515)) (lf 55531042086981) (lf 1711436586065756268) (lf 95663283666990)) (node (node (lf 5972959257) (lf 1153018271965249562) (lf 5972959257) (lf 5972959257)) (lf 12396716465226540187664) (lf 3359035) (lf 112156226535500)) (node (lf 3825606697) (lf 62129454243941) (lf 3539325) (lf 16912449622)) (node (lf 103916265447573) (lf 62129856716849) (lf 131948912230428) (lf 1022405086409916438)))) (node (node (node (node (lf 1597579) (lf 1022408385615937568) (lf 1597579) (lf 1597579)) (lf 101716906541208) (lf 958563) (lf 98964502642732)) (node (node (lf 5435957263) (lf 990876589812301836) (lf 5435957263) (lf 5435957263)) (lf 7047028805) (lf 3416479) (lf 918833288486420532)) (node (node (lf 1319067) (lf 855787294299766820) (lf 1319067) (lf 1319067)) (lf 1558312547387064394) (lf 3293521) (lf 8456405070)) (node (lf 12550758539) (lf 909355) (lf 704517) (lf 138554572243056))) (node (node (node (lf 581639) (lf 124809335046180) (lf 581639) (lf 581639)) (lf 138551150198964) (lf 2056419) (lf 704556)) (node (node (lf 10134659219) (lf 1153035863212032012) (lf 10134659219) (lf 10134659219)) (lf 13758980291) (lf 3178773) (lf 1026919679543509044)) (node (node (lf 2617548835) (lf 140750240579646) (lf 2617548835) (lf 2617548835)) (lf 2105505) (lf 3424613) (lf 1032270)) (node (lf 8781505959783715651750) (lf 8389533805) (lf 98961684070428) (lf 1022431474018287628))) (node (node (node (lf 1646737) (lf 1022431476971077688) (lf 1646737) (lf 1646737)) (lf 175926021652528) (lf 7986798679) (lf 837765193437495342)) (node (node (lf 1252013892092182534) (lf 990888684977258516) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 8707854109071898132620) (lf 3211559) (lf 12483280954)) (node (lf 11745419427) (lf 107598678076773038304280612) (lf 3391859) (lf 16912449620)) (node (lf 1482931) (lf 7584211023) (lf 639004) (lf 1022401787740766228))) (node (node (node (lf 42334217805837) (lf 1044959921408114758) (lf 42334217805837) (lf 42334217805837)) (lf 1026930679425286276) (lf 139104664395965) (lf 95665968021550)) (node (node (lf 12416393365) (lf 7674638256163890004000) (lf 12416393365) (lf 12416393365)) (lf 16174948497) (lf 3506491) (lf 13690945612)) (node (lf 11879653543) (lf 62129454227497) (lf 3441023) (lf 15301640282)) (node (lf 103915996881045) (lf 13577312605488510992432) (lf 131948912263196) (lf 1022431474689376278)))) (node (node (node (node (lf 7158066364012550996100) (lf 1022425977802244128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11585104751532957843482) (lf 974931) (lf 112158642372652)) (node (node (lf 3288604689) (lf 990879888347234316) (lf 3288604689) (lf 3288604689)) (lf 13490512069) (lf 3383707) (lf 1080962874132250676)) (node (node (lf 12819112079) (lf 8560118003799113007142) (lf 12819112079) (lf 12819112079)) (lf 12765696388194831515674) (lf 3424599) (lf 704590)) (node (lf 11068532859376786292748) (lf 1958125) (lf 15301910628) (lf 1022395190134030348))) (node (node (node (lf 1630343) (lf 124809335062566) (lf 1630343) (lf 1630343)) (lf 4228341807) (lf 2007157) (lf 8456454188)) (node (node (lf 14161207443) (lf 1153003977508569102) (lf 14161207443) (lf 14161207443)) (lf 44535388921869) (lf 3277079) (lf 112162668904506)) (node (lf 55528894341157) (lf 17248788641) (lf 3342697) (lf 131948912230484)) (node (lf 8781505959233624260750) (lf 7315693645) (lf 102259816349724) (lf 140752723214348))) (node (node (node (lf 7379454317793767374980) (lf 140752723574840) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 4765294659) (lf 1007707) (lf 918829989951537198)) (node (node (lf 1677910037) (lf 140750106034196) (lf 1677910037) (lf 1677910037)) (lf 12322920481182758551622) (lf 3391789) (lf 112156226469964)) (node (lf 1384489) (lf 9003074083391570215076) (lf 3449251) (lf 737366)) (node (lf 12550824099) (lf 8523735119) (lf 126450682986524) (lf 124807187431444))) (node (node (node (lf 918813498284261508) (lf 1044959922079203408) (lf 918813498284261508) (lf 918813498284261508)) (lf 98530627489893313900199942) (lf 9445872513900345000124) (lf 1080959575597465646)) (node (node (lf 50031738707979) (lf 120958896832544) (lf 50031738707979) (lf 50031738707979)) (lf 6107619411) (lf 3408193) (lf 1026932873683042380)) (node (lf 12416524453) (lf 128108608659625) (lf 126450682527751) (lf 131949851967578)) (node (lf 9002857884217955877012) (lf 132507057856689) (lf 15301640220) (lf 1022405086678351898)))) (node (node (node (node (lf 565253) (lf 1044959918857977888) (lf 565253) (lf 565253)) (lf 103916399648923) (lf 111830139851395718072385586) (lf 131948912164908)) (node (node (lf 11879456911) (lf 990888684440387596) (lf 11879456911) (lf 11879456911)) (lf 14564270277) (lf 3260681) (lf 12080283700)) (node (node (lf 12819062927) (lf 120958896963632) (lf 12819062927) (lf 12819062927)) (lf 1810641) (lf 3391835) (lf 737358)) (node (lf 91277957943850287122169870) (lf 1958115) (lf 16912523388) (lf 1022405085738827788))) (node (node (node (lf 598033) (lf 124807187660848) (lf 598033) (lf 598033)) (lf 12819325103) (lf 7852564565) (lf 126452293746732)) (node (node (lf 1220629) (lf 1153025967741452302) (lf 1220629) (lf 1220629)) (lf 12249124496039062568972) (lf 3490077) (lf 12482953274)) (node (lf 1026913085091496068) (lf 1153042465383121056) (lf 3539307) (lf 131948912263252)) (node (lf 7583703087) (lf 7315497005) (lf 12482723868) (lf 1022407284896333838))) (node (node (node (lf 9597722763) (lf 15235514556) (lf 9597722763) (lf 9597722763)) (lf 13624729795) (lf 1711436586065756268) (lf 1080959575597367342)) (node (node (lf 2214797333) (lf 140752253517844) (lf 2214797333) (lf 2214797333)) (lf 62127843434569) (lf 3522861) (lf 112155958083660)) (node (lf 7046766631) (lf 135805324288167) (lf 3391869) (lf 125352782102614)) (node (lf 11363716797751741530132) (lf 16175194287) (lf 8456405020) (lf 124809334915092))) (node (node (node (lf 9961448974183116652550) (lf 140752723837016) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1035937878814244998) (lf 14093884496544902529086) (lf 131953073193006)) (node (node (lf 18143888236557) (lf 7674737335355692335136) (lf 18143888236557) (lf 18143888236557)) (lf 48934106488855) (lf 3342663) (lf 131955086458956)) (node (lf 15637881001) (lf 1049465172316979368) (lf 360455) (lf 126459138850916)) (node (lf 1107989974287270054) (lf 141303419117745) (lf 131949851967516) (lf 124807187480602))))))
set_option maxRecDepth 524288 in
private def p14217 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb40a54147805a051a062c01b018909e6017827884f700bc13d448188aa120226bc56109ad13ee2b0852c89a3150426844ad8a8212b225ac5550969137e27d84de898313ec26045078a56141a25fc52b097d14a62a4853c8a2715242a344e38aae138a288c5570a2513ce279853689ff13cc28844d389e613fa266c5290a69128e29484d28917156c24544a18ab2133220fc553083d0e5629f83948083128c020449b8942010224cc49b0081123624c804080131234004448b891600224a7c23d07b2115407a8187129d13c627884fb0aea25ba4cbc455132d084e22c82128437116410d421588b2085210cc4590431119622984648627115c189430f88ae0c3a188c45706210c5622b8314869f0d041a74199877e06624d4c0a3000526461a28990920f00dc483497588b625d24c7c3d712ed240e22e890282ab00d40aa4283806e0a0a13fc03704fd09f601b827c850300dc140425f806e097a09fc025027d08a622e822888ef116c23b4079804201e2099c34b0265032e01180ca818f008c0634085806202121a8c02306a101de010807680f7008403d40c980460322066c02301990d561a2835486c30d1c1b0413d804a04f20a2c025028905060128140828700940a1426d804e09b2135c02704d509c6013827084df009c1374273804e09ca111c45d0445089622e8224844f11741134357868a0d5a23dc45b08f511e622d847888eb116c23a447388b611ca494c035131d02f621a80bd00d70e9c1d2806b12f5248647c8929049a24820d8c031006a06c246cc3b9026e064a3b1c44b089a1d8a454c8a911b2040c47d488f81fa040c447433f821e0cfa4adc45312b5269e21c83b508c3114c23044db8a92136a471c2ad1269231e08087f688c7114c2314899918e226408088e2934b0bdc188495b88c2139e4ad84e68a13152428449a3846207da262c1591071068e0d181ab045101ce02084c500e514c62a48530893b155424e804085cf0b9c078c0f1008106960d2815493431464259c5590965153e2b0854f083d254e09489530969131624f849a894b1314252499f806600d410345518aae154420f44c3898612a62ac84a892a71554263449f8ab61292185c30b0082127c28d40f1893a1554286405781e2015a292c44d05ee0c44292852b09de15cc4a9821681b7036c074830288cf24d421d8466862f085c4cd8316933b0ef4232499b89e213ec29345178aae145a26cc45901ea13622b4c4fb09e114ce2a48532833f06ec0cf44e78ad2139c23fc45508fe1064109496d876625b2485c343121525f622583d308f90d6e13a835a8a07140c4be499986f605ec107496380de099c15f455f893e010224bc49708f914f629e8394891f123c2af451f85ba0fc224bc4570ad215b424b848f0aba147c4b1838708c925fe0c5897e92e303cc0e343bb88ae0aac1dd89708ad7062c1d542558412095228ec56b0a3925f622b831306220e344be448388aa120a4cbc3d70905140e22985690ada125c247855d0a3e140a49fc45d127d26560c780fb12f309044bc41c788ba074c1208224838b071c02681c488bf115422f89691327115422583d308fd0d761a1835c932305cc0b68354931f0d1c1a581548a73125c29c839489bb141c29584dc8927124c292497f83a603cc22e897e931b11544c5845f1293157424b851d0ad225224c5c2ad07ae1154206841108fa255418749898ac2147a4b2c45d03a625924c3c2b1055e005a4c2c47d12ab255428f4983886a01a603482630176005a4c0c1c107dd25fe121822892fb105c23e497b86920d2c00b497988ba074c1144977889a11f2282c5490a0925d618c83c908f125ce1d982dd055201bc15e49718ada123c28f8569092e157422f8411061d25be22a847e92db07041f8496b868a11141e3835492d3256c2b4419d88aa0672485c27506b9121616d83f0833b060c11d81bb090a242c0ce4967872a148c2a4853c92cb0904111494f929e12124b1c457061e10442314961873e0e5c4b0447d88aa11f24b0c44506a9257e18782bd0a3a15ac280495d8a3a256e2b5855c89c31524270490b89c215242b8449f8a82127a05bc1d5086a02dc100490784b209fa258c4b1098b156c262490383a2088a480c1cf04010d8e228836291ff0cbc196840684ef05c44808285120505c6143829111fd01d601a817100ad001e48583eb120d000e01080748003001c0018001008209dc24c84fd8ab213f2297c45309ce13bc24b84930aba1494281c31106261044233c38708cd136610c841d0629066609b81988923116c1e3844508e90d4605780ca8333099c21f806f06820d44297849109b2140c0cc8393057d25662b584e692af053c0db4955891e15b24a9c38f08fd06661df819892a3115411e83d9030e120c4a7c941042d24f61a08441077224f24a6c1d103ed0d4e1a28352929712d42aa84aa929311541eb82ad08fa105c18744f98aea094c24ac49509f1251e0e98434928b11941c48212928711740e9822292770854209893a928315b4274c56109d106660378198927f074c0c58222927b04dc1a8493b842e0e24230493985420e0249bc4550a3a147c24b848f0aba15b422f838508f914ee1ca856d0ac214ea49ac45705ea0c3a499c56b0ad10d8e1a383e102a60d8a12fc25f05050dee025805103910de61bc805506f5) (ReplayFast.packedGroup 6 0x15741c78a6a85370d8c102829b04f913e61ec81bf09f2120a52fc41d0629281e0de8183140e065a4cec99d12dd13ee0e684fa93db1154536453f855614fa2afc29514bd034605680d083ab24a40ea451b815a146a259c0d909650e2e1c589ec851f023c2af4081811e020213cc28f04f127ee06e89fa93ff057c4ff435b87aa0d6a504c3c1141114ae0ba813e834b05bc0d2429782f614aa04ec05f013907ee01481fa84b30a5c12c4907852e241a536c3430a76264a535c959042529a64aa896e87130e141c489ea80af05ec02b4a67814a01ea532c3c908f5298e01580dd0939298602a804f03860f7c0e44a5f82d62976074849c94b7028c0f14299814a0b144f9427f85520aea0dac29904fd06b60da83a3035922de1e388b694b30e7423d40bb80060b2a05cc0bb0171295e02c808900e1295609781468abf0174040451b8032026406c8a54894b129403843098abe146c1844a5580560b4a522c0a5148912ce07e812883ab00440aa81d50965294e08081ec92a70a841374289858e01da0f6c05b00e1034606c895301a1078e030800282db00bc144406583da078c21a406380c601941d5413182da04c2040c2d5010109e612b835904f1027604e800294a308e40c2847e949f017403f4a4d85fe1fd2525c06712f5292604587c490470fac40c45d585f6175206bc0eb0fcd02ae06b80ab019d045e2158433022e044410346fb86ce1bea262c823098a20c2523c3fb06f1139607380df0fb90d8606381f281d703ac1b0420b8abe13941054a45858a01da521c345069228e2411c16502be208a3ffc7d701fa1ffa520c0ef13e928fe1a2834904e128f604880990f5d28ee00580c694730b1c13841eb83d60502264c55f099204a2107c053041d28de1f58844841f01541074a35867a0cd423940ed81da03323a3c74506ce1d1a4d0c0d113420c1a519c0b101951296252812894630a745124a2f868a0d1c0bf837f00a6083a0a0c34506960502516c00b00ed28ae06c80d0945300bc01587ec944f08641c9831490ff219c17d887e944b0d141a4826e94470d1c1a4827e85830b0414e826c944310ac219834706960804101824502a9287e41887e103ba215250ec345068e17dc2fe83670bf5286e07780cc8bab0d141a385d90bae0d9c2ea4a198ada13a410a4a178f66040c3ef48bf90aa093442348bd868a0d2414f826e91772074429824d108905060bb81409173208442b824d109522de222847a83f700ac0fd88b684b3096413741fb83f6045445c41fb805a22ec0fd81f9117e092445e4131826204f2111c1d308a208020ebc1d7031a088a1fcc35702f20d4a1fac3f907ea0eaa50ac3c3138308ac4e0440b862a124c2b9898e8813102c1cb840894270f14175840086b70d0c1ad4a1193121552507c46112ba15524a3c45d128d0f2e1b383cb130128364b7838f0425282e0e0819292e326244b8831493030ecc4c04a0986ea0f742004a078a721352502c48712bd280e1e6823913dd152e2aa84930aca1192283c5070a9513ee0c282128967114421a41f183a225340f880ef018d123627d854487370f840d742d389661232165c2d307360b2a500c0ed018d27fe1ac814893fb02642638128896712cc06749f9873a0ea416744b989a612e2265c9f9099510b61cb83a1059d0d8605780c685130a2424e420588a20f840a9836083fb081421681fc93f70bfc06849f98942052205cc0b9086927de0e7843493eb02c406349f380c201da23fc93312b211fa27bc4f709ea13a4499847e93e310cc215820293df11644f6852909da15c423f49ed882a106c4f5c96f13d32504109469f82ee04fa220c43f08821a7a4f3c45708aa1dea4f2c4190425143e07781e7041d0a461488876899b1334287414b825e052a4f1c04d0096083a3c0c2f705e61d0a380c6b508861d420d5c1ab013e070a22fc43908bd1ace3a687010d661e040cc864292d325a423249e183a6273a4efc96908c52776050807a93b7027403d49d987b225ba4ebc4470456074423a839d044d275606081de93a710ec2b049d1839a08524e7c23f031608a24e6c51d0975272e0a98206939304d40f049c78096031a1a7c13708820d3a4e2c3d90905270e21d84629383111c23a49bf85ea0c424dec2ad07b60b6210fc21f086926ee02f80168a4b03d4292454787b6151a21ec43d08c526e621d874a936f127425549b585ee0bd439b49b386ca0d524d8c04f04d90c4e4ae8312935f08ac23d42e5830a085a078c0f105c926ae031800288cf0bd4233493784ba09aa233c43b08ce24dc187856d135526b6499830f13570e3423e49a589260c424cec96908c11456282851492bf0c642ac494593120c3a49dc3c7088a11ca2adc3c70ab524d60bf83808ac30ef423044679312123c233455b888a0d4a2acc3c908e5155e155830e828b05d40a2437d82fa0df22aac2ad061d086e0c3821a8aa705d409e454982fa0e022a3c1830a511506155893480e70064039431788b20c5a29fc45712bd14f6229894489b30aac26c452588b21492233c45308cd14de229893a86b7113c1ad419d87b206720d1c45d0345069601a81a48a6b11544d2452d88a62672295c0a30391085e22c82168187006c0614139803a04e2038c01900e1034601580d0819f00ac067407f805201fa040c0290101052601681488297)) (q (ReplayFast.packedGroup 6 0xbac20343918a42149c2a885690722086216dc2db059d156622385588eb3111c4af44b185ea0bcc3ac43c7878e12c22adc26506ca156a12ec3b104b91cae06e89a085c30b8416b4477888e11da265c72b12990e362b4857509de124c17b838d12dd04e609784cb0271088607a822092ab0f5c34b494d87ae25ba4a3c3d907ae198a4a2c389133906560c181bd03290be622c818505520be24a1c535127f25544bb4937879a25da1bbc18507660dda491c34706f2221248dc23d07b2061c4f5435f855a0d7a486c23303510d761e9835c9207299c041840691f7294426a48f7877e08e40c288ca91ab24cc26a48cd804a008c0fb48cb87ae0aa44f74781847627623bbc9850a810e2e22a838a89bf116427484de883f233423688ca87170e2c20f85510ad215bc506438b87220e2a395ca110ad915ae1ef856a8a9f0ef44ce44eb81ea0c5a26fc2130a9d1346291852709b613042b48106897f137c29344b1804e00941ab44a586860f54156852886eb0dd4102404380861dea1cdc39b072d03ee21581d3048225e407d899f01f225ea021c0430876118c2ae851d11c61cba20dc18303760d521bbc3770431084e1c8841b04250ea605b891a8203040444b427f84ce09fa1cdc0f312f10686016802903410d7e1ed8528862303d41cb4255830a07041728a6f14c909361b28204828f051c26884b6816f02dc49141f180b6024407f84a483bf091c12688fa839712c409440bf8036007c17e404386be1e4439580430d9e1e5418c83c9017e1c0435a860303261dec06081cd05ea072c10c89d107260c54290852709c613040ef8105849204120e5c2f509d613bc2888493097e0bf418a810904ca0a9c03682d0832703d43bd40bf8ef61e4439587950632191c0e080430d9e06141d983c90c06111c22c82f501ea0ea410c841b0326104c0e580be83270b6c39783cf055a07c205fc2f503820ecc18885230a42149c26d8511092a064c532813500da0b2c1cd80bf020609540fa43a9876613b427784db0a26124c532831500da0ea2395c7030c06010c3678647030a07041aa84d50a3a08943bd41f183e20fc234fc0f50d3d1a060c28680871b0e3418a469f846e061c10b468185ea03d410b89a509dd041e0c2835500de0b9412581068bdb0d0c1ea85288aa703d411285499336085a29fc98909d2147e18a848d8726085a242c15303fd10d628e8959144d089607a822487c7026406843cb844a273408443a9854e0e3424282ce8737099417e439785ea098a15bc2b707e10dde20d85288087010c1afc4870f290d5603783bf032d0d4e46a88a5020623da17cc3bf0a51070e0bd81c284b7096c1594269823a0802131c2ad062909761e7851e844b0bd4110c2ab0629010e02184888107028c03d4049872e0e8416440438086012404181a90389020e1908049123e06a404141b194b2089a024c46d045601240d8821d0c060dec06680fb1352043c45441b193c20712024c1b1043a01220d8c24113c2020c49141a9847e24fa09ec539027a09aa0bbc2431205054602084ff05c504ee47888cf01fa2392041c08304d2190a024c7910c8e070449140438276010c24482351286074c112817700921e443c286470f16054435a4049846a1144190832b023a08044f181e313f2012209dc13b0911063607581f482a30eb41b383cb091a0d3a09dc043045611b435a87910c8e1e1430181c1026e030409d837b019a0514465413b919e24340658011028504ce0a9839a816f09244784083838206ec340406988a2272a024c6b50c8e1e1430181990e05010e2448043064222da021c3c7088a08d422e846d045602dc0c581d312f203cc07c80fb0086032c024808300d21ad2041c72b0eee0ab40c640698c8e09743014049878e11144d48049129a04c42a9813b128901261e384450a9206a4530801502660d4c135813b12c1010e1a283e1075601a40d881c90092010c04181b706be05444c141b186ee05d41aa40b984c60be2034c34507c20eac0d881af02620d7c0a88357086a009c03440b7845611b41e38445046a117405b897901e602e4228822084bb03040e088ce84430d141f183ab054e063611087810d6a180c0c6877a84431a943ac85ed05ea063634f8314817325e407c81d3045611141a2845d128e02e400a82f8816f0d141d4818d0442063c29c813d016e114412e4269837e182212ec539004e04f4197832b04ba09a44f387910c8e1a14301877b0e5e1e2c38183b307a20ab41a1806f140d0fe61d9806f05ba14fa12ec3f9059e027400181270086034c00b40b7831e11744a3825d126e0be405b89e300060cac4fc49618392029c216435f82620d7c1aa4549888a0f1c09e85490aa625821fcc26b06a70fe41c0835281730f1c2228539068a10d405c825d05f104f629c8055054204f41aa4a658766065a4c8c2cb059e009c4c3493993220d5449c8356929b0d541ab82a10a9125160db809f03911a7e06084430a42149c28884e309820bf40828265049227241ab453986ae0fe409e44d9889a1ce21cac2ab072a14a42b4852309b10d864bb82f7128a15b20f9c06100f107c629c854283af0c645324177888e075c0e8822502ee02c44a6869f03e505de0e881f1027e01440bb83609207062c4814a6f81fe094a189c2ab0626269a21cc4390e9d29b60c188d894d7) (q (ReplayFast.packedGroup 6 0x143c0758728831b06340bfc10301fe1f3a088c487073e0e642128111146a101a088c39f0732100c20388b902fe1672053c17d0ac502960ff839f068a0e641a3804f009a0dfc08880a7080a02941768785068a0d24027826d0696013409f86470e061d940c887a100de180a0c8c34d0e9d029e1a280fb03fe013c1a3804d06fe0e641cf80a7090e1002088c04f068e0d14026837f01f607fc1cf83990322029c08884008323013c1a38345009a0dfc0ff839f07320bbc2024111910211b443040fb822207fc35e80fb068a0d1c0c8817f0b3a143c3c1839f073208320c8c39f073206440bd84050656100a0c8c50f10c103ee07d8775032204440ff872d0146296c0e1c1c313c208c207dc191004203ec118811103fe05fc1cf8433068a0e641a58425145e16740fb852b041b1bfc203419182220d141a58753045e083409f81908eeb1af4430419182221d4c117820d0d7a0d141a387750a1e21841bf859d05420e941cc82cd068a0d1c41487a910b2216c15c8617032220fc3c1ca4710c51dd63a9822f086610944d14203874a0e6416688790f6e219c10183fb90fe1f8a117c1110d7a28bc117886084070ae437241138f3e20440c8880c8223044408988b9064222ea0b9c0430e85044e35e81ff022605ca0c6c8c70fa1044e3948783086610940c6823282230d1c1a581110e52044c0b78155040608c408589e0840707fc08886bd02e721841fd886282270444394842b0866044a088c1ff068e0d2c101877502e604423c7c04f009a158a3c1c6bd03fe0d141a5868302f222fc40f8775873e0e64201833d0809044608881548ecb20941a6884085870b0c13647538b4203ea3a7c1910f551cb61cc839f0e591af61b281ff073e0e6435e872d8dfe100a35ec6ff0d7a07fc1b28399073e10043418833069a28c44334729885610cc1a3834b040206944f841ff874207fc37fc0430ea11b3651b888083bb20cc42b81dd0fc51b2e1a2834912a51b1e021875283ff248c1a386c68227044c0ff46c78d7a0d9c3c546bd868a1e12358c3eb10951a0e1a2834b0a5504461cf83a7048a288408881b2840710ac21982028cff207c4118810840707fc08982028cfb010c3a6464f905e0d344324641874a0d141cc8349053a0b3e16782708bfb02d4525459d8546158a2cdc6030d6a03043a8453f924a24440c888ae87c30ab41b0419f8306067a0a9c3bd047625a44ec406983a627840c583e102a601a408d81b6882f105c18a43a1874217f220cc3d3030a0efc4f643a187421b2c3ba80f50f2210642778493071a1d9220cc239042e08541c7841d083225bc29f856c87430e8433f879104761dd4394876509f70bdc22684ca874327842fe80f901e606a40c582410f221dd42ce859b09f61e3c11586410d621ca432785210a4e1444260874b05ea110c06082fd02120994036806f0dfe0c641e482d102420e844ab89868c9f1dd41cb874a89f713ec29a87648c8b110c4ea44fb892615944dc846284c70bdc13144f1889e13c21c5c2f3089a0e2a246c4fb128210e21c6c239089a0bdc07a8315071a12322b1c347068a0dfa2a7c1850472256c2a7841313d1153e4b7840d12b511861de818509de159407a8461082608621afc4930ae6149c2b4835e82f305e409f406380c626a2294c44d05ee12042ae852c89e30f54485448588d626cc1f7445f80c2005a1dac3b508bd086e20e8417047a13c410d4389883a105c208823907122514535846087730d041dc44818a3a26b21dcc3b90a8d119e1eb83d90c9d10de07a850286bf08e41af4393889a17a20f4c6bd08921afa032c43703d20e4c03283b5131a115638684490e2d10de1c981e9086e118c2ae89330e3e114e4c78756888f08ec4e243938ef60e4c36781e90ea201941da8453068210dc21484610ac6157428e872f055a0e5c07989cf0c8e151c342439380ca07a41da843707261d443bd84610aba147430183110e5d0e4e0f480650472269c2ae893312b20d7e2418481071e279211ac18706bd07a6223879503d21154223874f00ca0d04396877907ae0ab447185230c8a0ee429441e9888e060432281850d9a10a4210846703d20e4c11a8229023a24021c9c4470c8a060c34181850d9a06041c783930ef21d3c17a8429047e08a40798315092615cc2414467888e19140c18683030a06a43664449889a119a213c3cd0905108e1b3835a82730bd4507406588921e1422480650cfa08ec1ec8783086e18ec2a7844d0eb9019622480650d8e12144ce877f0aba0f4c49989770eb9019622487830e8a139c22482390f0610dc33e82451326112433e81db084e109421184210efe0fdc0a981e900ca246409c890e890b08fc0d481e907ef10a4210848487570fdc1d544e787b2061c11e84e713850d76017802d06b9264e4ef8992933b1e0c21b84628f0711242238782930b0f5c23e498394d214d2261c2ad09850f461e783d10cc913e61b3878289870f5c1b0425d8382097214fc23b09f1016602c807e80af0a7c0138031013e015a259c08b0966130c52742278086257a0c7c07903e6063c11349618016012c064455185ee15520acc3c50aa104e60ac813892470d14491456b88ba15aa21cc44d12990d76225835c81f70e9c07d434f887e10e2169c3b9069d0b2e01682d2855f0bac16782cb085a0abc4a98a128aa3) (ReplayFast.packedGroup 6 0x13fc038417194860bb2094c01705da07dc0ff805b005e079c00080b1000a039c1a283490036010424e84ff098e009c51c807185da07dc3d787ad05d20b541f283eb0f2e1e9404f817b0391009e002810302510006058800501ce082417681f7004e0d141a48a2504e2011c02982c7147a035c24c8041093e13fc17188690f5e045c1658803020601c452b80010f8a0bfc2fe87ee822f03fc0f640d78036007400c80d70f3102c614e81f9145102060438113147a017c144402f85da0d1412c800505da005c0fb88770132039c0ff886f005e02043da801900e61322040c2ed1486005a02dc2ed002e0d141a4808100b602c451c87b481630bb400b808100b6001408b81f703fe0d141a4827104b20ad416387ad0f621ebc0178099063202c4075879900360b3a058c7ad005e1ec43cd82ff0b1e0c22040c3450696055c040816b02ca04fc413408190aa059c0b188470d0620c202dc2ed002e07dc0ff805b10fa21dc42a8005012200641768345069228941388259009e015415a886f005e05c428688bf05d20f940e44073800a0bb408180ff0fc202c4404405b800a0bb402d8073020603fc3ea80b10ff901ce176801703ee016c42780050122006408b81ff01022134017816d0a1a0d141a48a2504e2013c02a82b500e60ba40e083e5039220f202dc0050122006408b82ed002e07dc0ff834506920b0c10687dd144a09c412c8053056a21ac4fa816d100a129c07f805a841b0014048801905da0d1410680ff04b207dc1a28349144a09c402982b506320b2c167802f145203ac3ec42cf868a0d1c020830b09fe13cc17482e307d20b3c1b887730f120d3c09c42cf89f20d9c21d81390edd0b2e3ed89f5100508361768005068a0d1c1a4820c858700141768017068a0d1c1a48103041b09c418c85fb0bee180405282490769079e04082ec802f0bb4518801680b701c452b805b0f8e083440240f183d6131441582ff03f21fa206bc7a103d61e9a00bc2ed068a0d241cc8017074a0b3a00bc00505da0b0c00b809910e9005e06b888105960d14176801704b2001427282c301ae07fc43d87df10da006c0178337100e02d407881e6866f0d14176801704b221b401787df003621ec161887505960014272833713fa05b42af815f10a607e441b41e7868a0d1c2f281e70bc50cde3f980f101a10b2e1768017144a013c00281e3045f201c07e87de83cf0da41844017859627d416580cd002e079c42f40c78066100a00bc0d705da0b0c1cf8399002e031c2024017866e001408b82ed0586035c0ff880710ea2204429885f002e05ac0f789a9105e017c0e2801d0f92066c014822e818f26a400580c6866f0334165c6bd05d90b0604b80910f490a76017802d10690a1e15582390831052e078886c822f039c0728850822b055c49484c48227026452440e3901221dc3fa83e301c321f4526886e802f1b341d04005802e046400240dd82de045a002c005022a005c19b87c881af1b2c1764057815a1caa00bc00505da0d141a487bd12a628c414383491032005c04a879f068a28e440e4017853a05bc00b880f005a207c40c8293101a059400e80570936128c407881f02ca0d1412c81910295015e45e881b01ba035a00bc81f10320a4c3e882c10f3e0254089801701c2038c40980571035005e14e880d02de203c016881f02ca007401383450692126424f80170fee0df4529401782de203c018834b0692019c2fe80170fce02a416541138582207c14e839f068a0e641a3867f080a044c31c826d0c790df615a8270865305bc2158433040d0bf608f82068583276c163881c853b28c43418287873e0e6433f840507410456002882102321f32053c39f068a0e641a38379014e101a002c2ed073e0d141a38349000a0a1c4838115144a09c44a9829d05820cbc5098a1c858321dc16a886e822b0d1c483881705aa0452143c0050b9d043e1a28347021d05c61438a5c822b28c440c410f87fa0df2078c87b05fe1fca074c2f305f90016176810f000a03a4521881c81d300a41a283490f3e00640c68089117a207440a881b03ee020408881711032205c138895310260b5415a881f01d203c2002c00502290a3e44286b110f104561768323058102061a28258800b0bb41a3890705da167408782ed0652190451f82b50e4a023c142811505c6143428584b509520a3c04088050fca00144fd46bd80a62892320c2c30c821af2392c2c3058e21d235ec32f10f119061a3890705aa167651f82c710d90b0e1a28349053a0b0a160c641144901861a2834900c20b1c4d88288816b00cc05a82c0821f043c2ce881c81e30d141a387250e460d9c1b480f08b3b0c84410450f867a220a058c0b1018f289402980c685db0bb4432445f806226ea201c0af12f50bbe1cc8425022211d2106c031041906d61a3834903690bb6190886685830d2c1a4802108bd05be0b781a712510a5602f89a88523022c04b87c084db0d9c1d0422f936e293a106c02306960d2403380b1002d080e3f587f506b21fb20c8c191102d07fe0ff8295052621ca0ffc29110f907de1a28349058106464078359103d05f6442883b06b221c2088c1e7143503ee4428867069a20ca052c0fb03fe0e64212848708e60c7c0ff80fb02220e64212848706920d145028271014a01ec23a839f080205f405382a50406)))) (q (q (ReplayFast.packedGroup 6 0x5ac0b3891483230b740c8419581fe03f444641918ae205c61d885130a0a0aec2ad83ec82db01941a3845113ed05964df895d13a5058603289ae821f12042ae810e81b70d7c1c640d981b6094406c80e70605055e3af81990dd9055607a8219133614d20a4c39908e5051e1e68954828300cc01a81fc818701bc1d981850556089407a85230a4e141426d8569057a0d541f380c2827f10fc22186ae8273239c47583eb11d9007600f801d0032226a099c0f5128501760c283bf00b904be03281d1045606c2094c187047a085a08fc487142904661b382d2822f0f340c281c10472294407c89ef0a860ada08ac4410d5a110c3a24113889611343b041058c8a0304082410f88ca118c1c2840d092d042629185270ad2030a080c41d042903e60c283cd038223ec53240f78a920e5a078c07900f6002c4e340bd876602f205fc23912de15b4274848f08c6104c29e401b8032006c07a80f1021212f417a8511017d03c620984110032006c07a8109086a12ea077c23b09f502f600c801d0329005e00b80bc80d7005c0354075802e01d206ec3d901b9038e1db827e81bb11344c140d788ae08d2068c5d50001033e1ec821a818f0f341e840c388b20dda05bc3c5055d02c61e782e0815b0ecc50540ab83be02da054c22b0351023644b8905057223f2045c22b116d022603281f4805f00640174087809e01341c0408185160a4c498407380360064443407191ae040c453406189de15a42498567062a0e1c232405f837a29b202ec4570729016e11e818709d501560e6891a807f0f341f74025831608fc0994023879a2602010c3bf12c5005e00b85890afa0ef421d85870272164200bc57d0b3e008400b8137004600942c4803f0af2030420f40178b4216242c08017045615e42c182390d021642010c0210b2d00fe2c48023004a23240608578807b0aac1b0403b87820d5a01cc2f70a9500c6462810111c1009e133893c804311141e3401780ca073c466400981f207644e740058012005c00287ef011e02743dd4005800a00243f3801700420b144ee40218fe6002600480590012005c191800104ca0e941cc82c913b621d404787c88013005c0028031000a00fc3fb80ad007600143fb8017068a0d2c01087bd011a0174408852b004e203401c81b5001100e61a58021068e069409340098002001440b8257103e00e401e801f101e064409780090916134c267827900fa052201fc005002e015401f881880ab0014047809b0f7a204408f8328807f0a6440e403b800a005c0058a45103900c640c808f013a1ef2010c02106960d2422f4017802e0014018803b06720cc440e403b812a001440c833b10f100c600b800500aa00c401f805b00761f9c19a87f280b7206c19a887a807f000413283a507320b4419a8333104100ee0498089000a00ec01f8001068a0d1c02c87bd1022205c013816f04ae0bfc0c8827b0dd21d6c27e82670a320c1a02cc33d066a220a018c0170126022404a80050061015600b80930112025400281b5006320643e280dd1085005e01887af011e005c3cb4031800a0cb43cf4017800a04643cf4005807e0004048808b000a005c51e8797004e05bc3da87a3036a1eb412b835900621e6c090879d015a015413d84b9145501560da87ad05fe0c943d84031802e024404581230f2d005e0028017052a044a00bc34b000a0d14295808b0002009c00b87cb0f7e0d340da87c300621c8c13a875c80630d141a3877e802f005c21580b5000a10cc0b782fc802f00c4010805f12f600140b7802706960d142958039010e10cc00b80850336068c02c81b501a602a400083470fca1fa43f587ed040604bc12b89ff0d9201542674059800a017c04380850336005c018802112f602a40b7802706960d14295803b007a1fd441c88091062031c3f080fd110a0ffc02c80c3095e128452a405986960d142958297143d0156000801f068a0d1c097834d091603dc3b640278546043a00bc00500be00c4010897b06960d1429580a9148a00140b7803b007a021c4178837025e02140cd8147019d001604b809905220b04421805f148a2112000c2ed117a0bb41a2834912a60bb400b8345069228e40008055004e0004002816500b6055c0b48061007a07e402c4061868a0d2c09f882480b30d1c1a58155033605bc03087d30f421fa43df8059129602aa030c345069604fa02ac157068a0d2c09f84c4800b009c000805b002e1f84002814103ca2182002c03d000a0bb426281151062066c0b081f9108e1fd40b780ab0f9612dc25984ad1012016403087b4804f000402d82ed002e07dc0028345069228e40f580ef04b213144fa81f9004e01543da807301c501560f584c503f200f40b287a101e21fa43fc80ff01a1009e43e81651059000602d82ed002e07dc0ff8005068a0d240008873004e28e407787b113ea201428d80eb0fe1009e00081e710d60014176801703ee21cc04c887d068a0d2427287dd003605b42638271058e009c3d8402f8932127c08b400185da0d141a4837d05da005c0fb80050102005c17681f703fe016c01781e7000202c400280e7041204a40b880d700e21264020849f09fe045c02a87d91482200202ac1f703da03bc51282cb13ea013c02a82e907ca0fac0e487fa83db1f6c3e782d502421ee2038c0b1000a039c10480d70082) (q (ReplayFast.packedGroup 6 0x281407b86d50e260a1c30d40cf81c61c1a05fc05501b6031c22680bf02520bcc04d83d7047210e42b8856d09d2084c06781af0eb21bba094c3d702521d6411c84390ae215b44c484e90432084c31382f90dc104a61eb848701de1cfa05fc065017e0f0c1ef8487140a240c11c85250c3a1b5c0378245115502fe11c80be818f0f34063816d02e2062418c812883130f340f5805d030f0bd404d4171931e15c42b6857509b626242748495043208e40c4416d818e0f34071898f047203bc10a41338786121c239410583d20d5206dc0db0ea21cbc3bd80f50622148429384e3098215a408286b481b7036c38b80e30eae03d418886a30a4e15a4260852109c60412071c3d702e1036e02a80e3089a04cc0b682f3030e026c06d41878d4e08e42438245045a24ba0b6c6910d3a05561eb80ee82670734099844302aa1c7c226823902da10e20aac44d01ea086a099c1cd0266055411c848d0c4d04ce0aa870881b7036c34a40e382661d4439783cf0ef603d418882ad0212191a05dc2670176038a099c3cd018e04cc077875682e303bc3994133879a05c4099821f0d5105c622683cd0e8208642498573047225ba063c3cd0e2e113409980c682db07b42b6413980fe03dc31f4129825203be07a80ee82530f3431681eb047206140e083b301f20f24110806d94060fc403682a705b503de1b1829b04c205b2063c3cd0c3a0614528823909ee13544b7894104a9017620a87570dd6017431740b185ba05c202ac0c700aa02c4332867b0cde043c18880f50a46148429384db09c613042b481050c9a1d6430481070cad02c605880f7046a08e40db40f78cee19c432e8239090e11341eb84390ae215b427481ed0426192c3ac865505f21812058c6590cd2069c3334055830e04e40c380c7047a02c418c8193035e156409480f70eae113402a86a88253136409480f500aa1a720d7c4870741064e18c823d017e121c0ff8559045902fe38a85250e3902c611e8187016202fc07b81930dce232c1df862c83270f6411e84390a4a15c42b684e904261bbc067c2f90c6902fe05883d9047a061c0c980bf0a4a11fc26a841b0c3902c611e8187016206bc36f8733055203d40678316835f08f422685250dc2046c31341938e22154c36a4129847a04a42b48575129902c611e870901621c1a087c4870cf9031e0638193021e1a120c9c193047a061c27b847f09aa06ba10ac5710ada15d426d84e9092a095431341e989ba25ca0dbc65b0a4a19720c9c18702731cbc3b4877b032604e20d7c23d084e25442b680f509d2062612a863482730bdc1568214821f198433981a70cf102c607a80dc80c3113417b810e80b7016c0308795016204e435d82ad07ae0d843604139816203d406d871902030f5c077c2ad06be297c09c40b18d8a08e41228231125e0c84496406180c21b3c0f486c280c302c403087690e5e154424984610c8d035e021870e81631dec030c0b101ea0e2411c80610a6e257408040b18eae02c438f405b81ae016c36886c10d761b14077865080b7035c02d86870ed61cc43be82190a4e15a434f405b8ef203d40c487190cea0ab4067805a831311340c481a78432124c2b98239087106264a7866281af035c36786c30d7e119c1f086b881af035c0c480f50a5e1a7c34241898ef6035e06b81df0e2e11344a7866081af1c7c058867109ce1cca05fc44d0dae253c32940b1889a02fa03fc27507aa113c1a182f7055a086429185210a1214cc28b82d905ae02c41ad8301060a0fa416f836b14c6035c0d384ab031201fa033c14f035e019c0db40bf87ae02fa11ac35f11c50406080851e845f09742838972844b0ab44b38550844315142a684e909ae125412a421f839a110c11c838a83db0bcc0f6421b85ee086c29a415581ea05541c78942843711641c8421981ea098a10bc2f70441032600480c8842b08dc18b41ed888607b2106c29306e613341744203845e20720d2c8d711f203f44744105839a04144e8413984722864241411b8f02235420d409b8472132a003c139000e03fc04d406780ce027c08d81a501090576000826502b907fe1e1847883f30ab420541f7879a11343bb41f5879a24fc18a41ed839a137a0f5c6e7022e18b20f3c3cd128502ae0f189e3015503a61d783cd0a9d02ee28a80e8815702ac05d88f4814f0e7c1cc80a7080102ee05580bb075105360a681fc81ef03d407b41e5877625f20efc98b1292118a0ecc08d03610226044823282fb05f42c941a788ae129208bc3b1022d01a611f8068814302840d341cf888a1212017c091005d052621281488397117410f41bd920a236c08188ac836b0eb41d9863a83631bec37a41a7945a28020cdc19b121101c603888f8832b22640ca88c30206224204dc8a111660fac4574031813600c2003c00711e506960d381fc834707440c7419b91ba040c458418d91e2227c08188ce82ff0e641d282c882f71ffc40a40df809e012c18640bb849624aa04dc88f118203fc4454097831a1e7c0bf879901fa1e7203bc0bb00ed024e0e080de8103020404b817a810305ec04d8093112900ae1428080805300ac01488b482f705ec0488099113905ee449809511dd05d60ba817b0111037e0df8606818b037c0e580c482bb0e641d282cc82b705740cd816902b6245a0cdc15d1226057c48e415d82ba) (ReplayFast.packedGroup 6 0x237c0648926801b18d43a086a90ede0664377400b803600e4012800712761dec008895f0c8e00a43978769055a1d4422b87010aa2148c29084e307421ad429980c10f0a090409b83b908460784342878b04120fda003c0390036009418c847108de001c006800b00260084015803189861bac39c86a300de0bd4060805d079625fc339402b898618ba010c6350e821d5c00ec44d0d521bbc060819900de046c3b78679068a0dd44f0856b0ee6097c51982751111004e3bd80118c8e1d44258859b0e0601bc02e83cb12fe1a12005c71f0c421c3436d82f5055601bc1df854100ba148c290850509c60afc01082650d32198439184430182062c12183df0a7200ec4bc820900cd001e01c8319003601cc00382ad00160f5c1b0862f074208bc375400b808200c400583a100aa1c0a005c2ad0c62185c3218551079e02c42914007803600e4012831900e611bc238845d00ea1cbc02f80ed1466032406b80cd0196286c02980510096035400980110016002405982f1010a09ac13e813d02860754040853f03f600741c1815b0056001c173407580f21892039c71f00e60e8411786ee80e718dc03a807280bf01e402f870b136a1a5c36c805d018201bc32f897f0795017e1e681c100fa017c36a86891286030407988d10646020c0ca405f838207dc03786930182017a03ec707007a1b4a03cc61f0c2618640fb861a80eb0f5c31986150c5a0aa40c8898e80e718cc30686150c76189c31682dd0886030405d405f91a2020c4464055838225cc0828501030214741cd404181861d32018c6b3018612c401880410aa2148c1fc853109b61bdc347811900be0b4c37e824d0cad01060ab86a4806304fc30786310c2e18ec06082dd017500a617580b7018e078c06f833e801b01e403d8a670106240c007800d009e013420483dd027a0dfa012c01b007200940e38321005204b4095810b021a074c4b28055073a108423d40298482074c4b2839d08f61084519835303c6278c1344025865e006c01c846d0126090c4f0807f003600e4049802513c228cc2368487031a0e841958487133211b4018807d04920474121848713320504004846d08d611a411181fd029a04c40a781c912722644027808704e607640cd4025803600e4049824308da06e44f080ab003600e404989e1146606e4121818b08da11ac23484870062091c125807d00e6278c1078025050224d40cd8169019e0c9c195811d024209dc04081bd005206cc0d6842d026201d449c80d504e6010404684ff05d1024e01c846d090e006c0e28093013a08740558039090e07142368a33031902760498039090e0714236801b017e04ec04e83510482049a049c039090e024c1d040d780f2258403d40cf837211b42358469090e0cac09081bd035a0fac098819b12720de2064c1c506f6032205fc8f111ca03fc44f407f94b602aa03ec8d311ea040c4514055840e08041078074808718dc35586f100aa1d0a018c031043a22a201cc0bf0f2a00e400d807f017e010c22e807d01c61c6203ec1d1139e03cc17b81f903a2273c079845d01ad010e01c890d003500e605f807f0072010c3b58731019e15441f287310d0e0f6c15682f708ae148c28485330c9201741dc87050f0e0bac504807d0f19033e02187310f261a1c1ed876b08ae06fc32481c50766060c4248224818f0bac4ca8979074627e44d481588087251c021871901de19d2021c94707c2010c31140bf80fe006c05f80c7019e07444e780f30c8e05943a840c78036243405fc07f019e1da43978551092615943238685055a115c1de8561017e1044291855480fb0ab413a835b09e226f416b815f00fa083205fc561081e151a03fc779017e1dea01cc01b00fe031c01c80db0d8d017602e855681b7117406d84c3020e19d4071c0e3130a03dc3b1410787ae03be11d848301c715b44c488e30e75036e0e8845d0e32188c02189cf01e6035e38c894307a603dc393404385ee251c33189770476060c0dd85710ada15d426d8989092a094c1878387032e03fc4a14039818e036c02180d70e7a00e41de864681b7031c067c1df08a9031e3bc8173017f1c7c3ab898f0ada123c4e1852d0c4d01fe00d80bf00fe1b1c11980cf018e1d9a067c2330e32071c0d480f3128e250a063c2f7131e0ab44b8856c80ff08cc00d80bf018e01fc307869b0d4a0ef401c407f80fe031e0ef80c70c1614a434940c7887a157428e81c701e6140a03fc43d0aba147406b855100fd02fe119877902e602fc35484530ada123c21e40bf8e22187422681530352197203fc0430e79017625f841a80b703940a8405583321dc200dc01b0d9e006c02a86be807711144e4803a80ab006c36184c30d71006e02d845b00aa036c02e801b021e1d6403f80bf0ef60c4429385690982148c26d80f50e06041c32340bf88b21d0c39e862b0dca086415680f7030a0efc29185ed0e9101fe38d87210c4a1b7407a84d1042d006e032845b017e01fc113801a80ff1d0c2c5873d00fe03dc3a440bf80ca1c3c11380be8037116c05f83cf0186031c07a8311055a006c08481390c61031e31b86f1030a070408240c38e861cf431586e505ee0fe205fc7210e1e1b74061862480bb036c02a80c7017e033c07183d701de1d6402e81870c5a23dc37340ef87ae121c077875481c7019422d87110e2a))) (q (ReplayFast.packedGroup 6 0xbe0188037005e00cc01a8031045605dc335823b0e8203cc06e87368067047c018402f806200cc0178744806f275c190812e806700cc01ac03500ca08ac0eb86e50c56177c0d1806f0012229201ac0070bbd00ce3a08629006600c411582ab079a0eb41a08457035219b40c1853b088d00ce3718033006a0c641e48025003616e201ac01b0b4500ce18c83c902c200c600385da80470f34011402f8456022c1908490804729442a18022805706ec2d34029837e16aa004c3230011009e00385b4804b0f341d981c1030a294407c854300d9004e24380128043059c0b583ee802f0f3411c80171301002e155800a803b00740048926803b0c8c4934017822e005a006c3b30382136c289800c802f0f341d9818501f2070417280ad049e0fc4129816305260394017401583b6001a001ca0506320bac0ac8445016e012420483dd12a60a84007837f009a000a009c3c308b6281418c8159088a009405b400d815a04d40e74009801200342f84009801a00243018013002a0e4c17a809b0b9d00562dd84c30b6d002600680170632009c30185c70726265408f83c30632004c2a08523092614c42b987810b5600244f081a9004211bc05c802908a200ac159825b002a14e400e402b92fa16ca013c00d002e0c642e3860307420e4c15583cd06c21ddc2e8400d8036001c00b811f045605dc190822b1382275c00681c51482248200ec5a9004e17da006c1a5001a01c2000c001003900a600081ca804b00040314021800215aa00fc00107e9005e01c80170be6174c2fa89c30aba24cc2e6898f0bc1005e01c86010072005c00f84490bd1007e0ef85c8802f00e430140138b92130c2e8400581320542000c013000a0004132801f1102008400b832d02fd005e0008013000a005c3d98029004a001400980ed000209941a2885f03de193c37a4029800a21ec00980010fbe0bec37180258572143c43a4017802602840128016803f00140008265005600a40bf801e80570d1c1a2837900260cec19c82a5014d007e1a3834506f20f94002800110f60a3401287b3005221d415c809505d21434002800110f60a34009801f0056280407680af0fe6298c42f811103de214c0b1882e8057001443d80010fbe0bec371402980b2004a012c013073e0e6404188fe8027001400981490656004c0128005064e0522012c005002610940998005000209940bf8347068a0de443a8881002e009415c80f10f6500961a3834503621bcc13686f88027004c010c005064e220a009c021065602940098a23009e014c002800104ca05fc40e887b01ce00944fa80310079009600280010fbe0bec015401380260014000826502fe21ec146834501d61fcc0a5802900720092014c0570dbe1cd439d83130e65004e000800510f600a4052839f07321f7c17d8033080a00144368875000209940bf802b013e028c3e4801305aa1722019c00510f600043ef82fb04ca05fc3c7802b868e00ac2e085d30bba07942eb402b800a080c4f98012805312240104017868e0d141bc8005000221ec44087df05f6005a012c5e304ce170a010c883000b0c7c002802506420c7402380a700420a3c01b80350d060102010c025006e00cc1a283470b1a16542cc826d01c1001618f831d0009005e1a283470e8e1d2a002c323064200ac00282ef00890016015803b002e0474015831900521a0c00280210086076c0254051847216fa025c00104ca20843f183fb0189010e02181dd073e0e6451784011331005e00b812301a601aa00bc425012e012c2158431086610bc00b8399084a11d41d3843300a208b4092822880a305bc215843302ea06ac103403b86320e7c1cc80f103e6020c03d804f009a158c202805108da05ec01d4051810600a2025c001073e0d141cc8347080e0de450e828f10fa1f8417d85d8805700ac190886280570c84015815d063500ae0158111008b03ac394802880570e7c1a28399068e0c6c0158a5b016a101c1bc828f008900ae1cf843300521a0c051802b14260a5c044402b838600aa014c39f068a0e641a38407005101161a3834506f20d2401c8283143a03842f3404380020d142d885af04ce16b2020c00104ca0d141a380fb02f900f6000881d10ea201c3d982b903e100ee42e886101a21f5a018c00104ca28ec03b402b88660d141a58179011100a61bc828f0741009602380450ac5008641087e301fa040c4058a5b0f6d00761f983aa8027285c40e401192d609ba006c3c903e5001e01c8025000e25d400d8491001a0044021400d804a001c4ba801b002600741e184750852063c00686a309861a62006c00d114d00760128007002625d40a38073004200743508693045e1a2a00ec361007a0ab43444013804a001c4ba8491003600a41e184750852063c0108013114e01bc3754013803a130c009401d8e82007438f4021804218d2014c025000e25d400d80730056030446b8a1b019203b449040138e461c340cc86da801b1a34037860c80170bdc0fa400780720094003893b0036002c00680210056004c01d8029006100ee3918699033200a436d401380260ab41eb88e306c2124c2b9899708fa08ec08980690ce5004e00980c10d31004e00981c1074100ae26c870d055a26142b68989061e0bdc39c402180561882006c93b0c6a1d0400680290d520e840e080c10027) (q (ReplayFast.packedGroup 5 0x142f8800300c2180a001c5e900061da400386bf0016157428e84370ead001e0038003001a15b42478008801b11743b4897d0ec2111c07b86728017000c004c9c30e7100060008038800b000430040038ece000600480050006001c005801100020e82001c00900620024006800b022a001400180270b7e08e40e685bf071617a2006c00d0006171a006c009000e002c2fb8009004e00bc133800d0a4614c449e85a8801b00342a0802e800b002401a40038012001a000c00508b60c640018001016d00360068009800a002400e400d800e17c2005c005001224ea002c6ff000a006c24380110741001624383a1001e001400a86110456001c2d44005890e0e841908015000a002c31a848707420054190800500160084310400b847211ac1e6818514a2045c012800d09ee13542a1858509da005a002c239002a11ac24383a1079a0c840058005030a03e40118a51022e009427b801909aa161437a8253049e23641b6836f01ca02441054005800a18d2005c211090e0e840e0801b0b51001600284870742070400581010c41002e24380130741001624383a1002a06d42358321003e0014009800b0c5d004e07a8010800b18ec2bf857b036a0844002801300430554008400584720f3427b847f1406094c1278543055a008407283ef07e20db4002401f84720f340c280f90046294408b802509ee280c00c85430b0a1bd4129824f055a25b41b6836f0122016a00ac4870742004400a802d03ad005600a82110035005624383a106420054013806508f60e744b286110d7208bc35b400f890e0c8400781c101520714115891e801f001c00740138c42061435c4001802605145308000803b11dc115801b003e019423983c3003a11dc115855908b617142d385ef055616f42ff8239083203dc2fc401d838a00742d58029005500b60328006803f180c008c5a9001f17a400f8011079a00cc2d5800f12da17c41e6823b089a1e042b884e1033e023c26d80bd052606740af802d05ee11343c0856f0a2e08ec14f80d9099100ce01989e101e6079c2f84033806e15c42b684db09c214cc28984e90066007c0e083cd0b5608ec0d080170b7d00ce00f801106ca08142df8033002d00de22683cd00a225ba00fc3cd09ea24cc4bb85e880230ecc0e0803f0a8a26242a189330022007c4c783cd0076278407985e108fa0ab420b401f8766070401f8543126624dc2e540118766070401f800f8a2600da000c083079226a4158800f014626ac00f800100220b2201bc571006e16aa01dc03b0bd616ec07485a4807716ec2d281170dd60f2418c8024806f0e4c3c04035800e180a019c35d0aed) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14217 : (runProg 6 (evenMask 217) (s14217,get4 s14217 0) p14217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h30 h32 h46 h60 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6266,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u91 Z1390 91),Z2906,(R (R (R Z4901 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z303 u15 15),(R Z6694 u46 46),(R Z303 u15 15),(R Z303 u15 15)⟩,(R (R Z1816 u103 103) u107 107),(R (R Z3234 u47 47) u64 64),(R Z5309 u127 127)⟩,⟨⟨Z657,Z7469,Z657,Z657⟩,(R Z2210 u47 47),Z3671,(R Z5704 u127 127)⟩,⟨Z1023,(R Z2717 u124 124),(R (R Z4302 u60 60) u124 124),(R Z5859 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6346 u64 64),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1481,(R u121 Z2930 121),(R (R (R (R Z5145 u60 60) u86 86) u103 103) u124 124)⟩,⟨⟨(R u68 Z371 68),(R Z6828 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1860 68),Z3357,(R Z5386 u107 107)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z7651 u30 30) u64 64),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,(R u112 (R u111 Z2483 111) 112),Z3737,(R (R (R Z5731 u103 103) u109 109) u127 127)⟩,⟨Z1154,(R u117 Z2744 117),(R (R (R Z4726 u60 60) u124 124) u127 127),Z5974⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6462,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u91 (R u79 Z1591 79) 91),(R u57 Z2955 57),(R (R (R Z5187 u60 60) u86 86) u124 124)⟩,⟨⟨Z459,(R Z7064 u46 46),Z459,Z459⟩,Z1961,Z3458,(R Z5557 u107 107)⟩,⟨Z914,(R u57 (R u53 Z2512 53) 57),Z3823,(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124)⟩,⟨(R u32 Z1197 32),(R u117 Z2780 117),(R (R Z4839 u78 78) u106 106),Z6054⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6562 u30 30),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u65 Z1700 65),(R (R Z3180 u30 30) u64 64),(R (R (R Z5265 u60 60) u103 103) u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z7303 u46 46),(R u4 Z560 4),(R u4 Z560 4)⟩,Z2040,Z3540,(R (R Z5664 u106 106) u109 109)⟩,⟨(R u4 Z982 4),Z2661,Z3875,(R (R (R Z5808 u60 60) u107 107) u124 124)⟩,⟨(R Z1314 u30 30),(R u117 Z2845 117),(R (R (R Z4868 u78 78) u107 107) u109 109),Z6162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6286,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1394,Z2910,(R (R Z5072 u86 86) u127 127)⟩,⟨⟨(R u4 Z335 4),Z6741,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1828 4),(R (R (R Z3312 u96 96) u124 124) u127 127),(R Z5352 u103 103)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7484 u46 46),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z2267 u48 48) u60 60),Z3684,(R (R (R Z5709 u103 103) u106 106) u109 109)⟩,⟨(R u53 Z1043 53),(R u53 Z2725 53),(R (R (R Z4578 u60 60) u106 106) u124 124),(R (R Z5866 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6362 u30 30),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1499,(R u121 Z2934 121),(R (R (R (R Z5154 u60 60) u86 86) u106 106) u124 124)⟩,⟨⟨Z387,(R Z6852 u46 46),Z387,Z387⟩,(R u53 Z1874 53),Z3382,(R (R (R Z5394 u60 60) u109 109) u124 124)⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z7696 u30 30) u64 64),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,(R u112 (R u111 Z2487 111) 112),Z3756,(R (R (R Z5747 u60 60) u103 103) u124 124)⟩,⟨Z1162,(R u117 Z2751 117),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R Z5990 u30 30)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z6489 u64 64),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u32 Z1612 32),(R u121 Z2981 121),(R (R Z5192 u86 86) u127 127)⟩,⟨⟨(R Z490 u106 106),(R Z7085 u30 30),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1971,Z3472,(R (R Z5578 u60 60) u124 124)⟩,⟨Z940,(R u121 (R u117 Z2550 117) 121),Z3830,(R (R Z5782 u106 106) u127 127)⟩,⟨(R (R Z1234 u86 86) u96 96),(R u117 Z2787 117),(R (R (R Z4849 u78 78) u103 103) u106 106),(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6630,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1744,Z3197,(R (R Z5269 u106 106) u109 109)⟩,⟨⟨(R u4 Z566 4),(R (R Z7361 u30 30) u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z2056 u48 48),Z3591,(R Z5675 u107 107)⟩,⟨(R u4 Z989 4),Z2670,Z3880,(R (R (R (R Z5815 u60 60) u107 107) u124 124) u127 127)⟩,⟨Z1327,Z2871,(R (R (R (R Z4873 u60 60) u78 78) u107 107) u124 124),Z6178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6302,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,(R u57 Z2917 57),(R (R (R Z5112 u60 60) u86 86) u124 124)⟩,⟨⟨(R u4 Z345 4),(R Z6778 u64 64),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1836 4),Z3333,(R (R Z5363 u103 103) u106 106)⟩,⟨⟨(R u79 Z736 79),(R Z7556 u64 64),(R u79 Z736 79),(R u79 Z736 79)⟩,(R (R Z2318 u46 46) u47 47),Z3696,(R (R (R Z5717 u103 103) u107 107) u109 109)⟩,⟨Z1088,(R u53 Z2732 53),(R (R (R Z4638 u60 60) u109 109) u124 124),(R (R (R Z5870 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6394,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),(R u121 Z2942 121),(R (R (R Z5164 u86 86) u107 107) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z6879 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u117 Z1907 117),Z3413,(R (R Z5412 u60 60) u124 124)⟩,⟨⟨(R u65 Z840 65),Z7801,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u112 Z2491 112),Z3780,(R (R Z5752 u103 103) u127 127)⟩,⟨Z1178,(R u53 Z2756 53),(R Z4793 u78 78),Z6010⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6514,(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R u121 (R u91 Z3040 91) 121),Z5233⟩,⟨⟨(R Z515 u15 15),(R Z7117 u64 64),(R Z515 u15 15),(R Z515 u15 15)⟩,Z1975,Z3503,(R Z5586 u127 127)⟩,⟨Z956,Z2585,Z3837,(R (R (R (R Z5787 u60 60) u106 106) u124 124) u127 127)⟩,⟨(R u121 Z1268 121),(R u53 Z2810 53),(R (R (R Z4859 u78 78) u106 106) u107 107),Z6110⟩⟩,⟨⟨⟨Z250,(R Z6650 u64 64),Z250,Z250⟩,(R Z1763 u106 106),Z3204,(R (R Z5277 u107 107) u109 109)⟩,⟨⟨(R u68 Z592 68),(R Z7430 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z2079 u103 103),Z3596,(R (R Z5686 u109 109) u127 127)⟩,⟨(R u68 Z1004 68),(R Z2690 u60 60),Z3884,(R (R Z5827 u109 109) u127 127)⟩,⟨Z1336,(R Z2883 u64 64),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z6214⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6326,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1472 u30 30),(R u57 Z2922 57),(R (R (R Z5138 u86 86) u103 103) u106 106)⟩,⟨⟨(R u4 Z352 4),(R Z6792 u64 64),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u68 Z1851 68),Z3351,(R (R (R Z5370 u60 60) u103 103) u124 124)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z7588 u30 30),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,(R u112 Z2388 112),Z3725,(R (R Z5723 u103 103) u107 107)⟩,⟨(R Z1101 u30 30),(R u117 Z2738 117),Z4696,Z5958⟩⟩,⟨⟨⟨(R u4 Z144 4),Z6442,(R u4 Z144 4),(R u4 Z144 4)⟩,(R u32 Z1557 32),(R u57 Z2951 57),(R Z5179 u86 86)⟩,⟨⟨(R u65 Z430 65),(R Z6945 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1937,Z3430,(R (R (R Z5539 u60 60) u103 103) u124 124)⟩,⟨Z888,(R u112 Z2498 112),Z3801,(R (R (R (R Z5758 u60 60) u106 106) u107 107) u124 124)⟩,⟨Z1182,(R u53 Z2760 53),(R (R Z4816 u78 78) u106 106),Z6030⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6538 u30 30),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u65 Z1689 65),(R u57 (R u53 Z3123 53) 57),(R (R Z5258 u103 103) u106 106)⟩,⟨⟨(R u4 Z551 4),(R Z7141 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z2003 u47 47),Z3530,(R Z5659 u103 103)⟩,⟨(R u4 Z973 4),Z2623,Z3866,(R (R (R Z5795 u107 107) u109 109) u127 127)⟩,⟨(R u121 Z1280 121),(R u53 Z2821 53),(R (R Z4864 u78 78) u106 106),Z6142⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u86 86),(R Z6670 u64 64),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,Z1788,Z3208,(R (R (R Z5289 u60 60) u109 109) u124 124)⟩,⟨⟨(R u79 Z637 79),(R (R Z7452 u30 30) u64 64),(R u79 Z637 79),(R u79 Z637 79)⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3619,Z5698⟩,⟨(R u68 Z1012 68),(R Z2713 u124 124),(R (R (R Z4038 u60 60) u78 78) u124 124),(R (R (R Z5835 u60 60) u109 109) u124 124)⟩,⟨(R u91 Z1375 91),Z2901,(R Z4894 u78 78),Z6238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6270,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u91 Z1391 91),Z2907,(R (R (R (R Z4902 u60 60) u78 78) u124 124) u127 127)⟩,⟨⟨(R u79 Z315 79),(R (R Z6698 u46 46) u64 64),(R u79 Z315 79),(R u79 Z315 79)⟩,(R (R Z1817 u103 103) u107 107),(R (R Z3235 u47 47) u64 64),(R (R Z5310 u60 60) u124 124)⟩,⟨⟨Z663,Z7474,Z663,Z663⟩,(R Z2212 u47 47),Z3674,(R (R (R Z5706 u60 60) u124 124) u127 127)⟩,⟨(R u53 Z1027 53),(R Z2718 u124 124),(R (R Z4410 u60 60) u124 124),(R (R Z5860 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6350,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1495,(R u121 Z2931 121),(R (R Z5146 u86 86) u103 103)⟩,⟨⟨(R u68 Z372 68),(R Z6835 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1863 68),Z3359,(R (R (R Z5387 u60 60) u107 107) u124 124)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z7656 u46 46),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,(R u112 (R u111 Z2484 111) 112),Z3738,(R (R (R Z5740 u60 60) u103 103) u124 124)⟩,⟨Z1158,(R u117 Z2745 117),(R (R (R Z4758 u78 78) u86 86) u106 106),Z5978⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6470,(R u68 Z160 68),(R u68 Z160 68)⟩,(R u79 Z1593 79),(R u57 Z2956 57),(R (R Z5189 u86 86) u127 127)⟩,⟨⟨Z461,(R Z7067 u64 64),Z461,Z461⟩,Z1963,Z3469,(R (R (R Z5563 u60 60) u109 109) u124 124)⟩,⟨(R Z915 u86 86),(R u57 (R u53 Z2518 53) 57),Z3826,(R (R (R Z5767 u106 106) u109 109) u127 127)⟩,⟨(R (R Z1229 u86 86) u96 96),(R u117 Z2781 117),(R (R Z4840 u78 78) u107 107),Z6074⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z6566 u30 30) u64 64),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u65 Z1703 65),(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z5266 u103 103)⟩,⟨⟨(R u4 Z561 4),(R Z7306 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z2052 u48 48),Z3566,(R (R (R Z5669 u60 60) u106 106) u124 124)⟩,⟨(R u4 Z984 4),Z2665,Z3877,(R Z5809 u107 107)⟩,⟨Z1316,(R (R Z2857 u103 103) u127 127),(R (R Z4870 u78 78) u107 107),(R Z6166 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6290 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1418 u27 27) u60 60),Z2911,(R (R Z5077 u86 86) u103 103)⟩,⟨⟨(R u4 Z339 4),(R Z6744 u46 46),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u4 Z1831 4),Z3319,(R Z5354 u107 107)⟩,⟨⟨(R u79 Z732 79),(R Z7488 u64 64),(R u79 Z732 79),(R u79 Z732 79)⟩,(R (R Z2268 u48 48) u60 60),Z3689,(R (R Z5713 u103 103) u106 106)⟩,⟨(R u117 Z1064 117),(R u53 Z2726 53),(R (R Z4585 u106 106) u127 127),(R (R (R Z5867 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6374,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1533,(R u121 Z2936 121),(R (R (R Z5156 u86 86) u106 106) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z6855 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u53 Z1879 53),Z3385,(R (R Z5396 u109 109) u127 127)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z7701 u46 46),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,(R u112 (R u111 Z2488 111) 112),Z3763,(R (R Z5749 u103 103) u127 127)⟩,⟨Z1163,(R u117 Z2752 117),(R (R (R Z4781 u60 60) u78 78) u124 124),Z5998⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6490 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u32 Z1614 32),(R u57 Z3010 57),(R Z5200 u109 109)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z7091 u46 46),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1972,Z3488,(R (R Z5581 u60 60) u124 124)⟩,⟨(R Z941 u27 27),(R u121 (R u117 Z2551 117) 121),Z3831,(R (R (R Z5783 u60 60) u106 106) u124 124)⟩,⟨Z1235,(R u53 Z2807 53),(R (R (R Z4850 u78 78) u103 103) u107 107),Z6094⟩⟩,⟨⟨⟨Z225,Z6634,Z225,Z225⟩,(R Z1760 u106 106),Z3199,(R Z5273 u106 106)⟩,⟨⟨(R u68 Z574 68),(R Z7387 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u112 Z2070 112),Z3593,(R (R (R Z5677 u60 60) u107 107) u124 124)⟩,⟨(R u4 Z990 4),Z2673,Z3881,(R (R Z5816 u107 107) u127 127)⟩,⟨Z1328,Z2878,(R (R Z4874 u78 78) u107 107),Z6182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6306,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1469 u30 30),(R u57 Z2918 57),(R (R Z5127 u86 86) u103 103)⟩,⟨⟨(R u4 Z346 4),Z6781,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1837 4),Z3337,(R (R Z5364 u103 103) u107 107)⟩,⟨⟨(R u79 Z737 79),Z7567,(R u79 Z737 79),(R u79 Z737 79)⟩,(R (R Z2319 u46 46) u47 47),Z3710,(R (R Z5720 u103 103) u107 107)⟩,⟨(R Z1098 u30 30),(R u53 Z2735 53),Z4676,(R Z5871 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6398 u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R (R Z1552 u78 78) u86 86) u96 96),(R u121 Z2943 121),(R (R Z5168 u86 86) u109 109)⟩,⟨⟨(R u65 Z422 65),(R Z6883 u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1919 u103 103) u109 109),Z3422,(R Z5414 u127 127)⟩,⟨Z859,(R u112 Z2494 112),Z3789,(R (R (R Z5753 u106 106) u107 107) u109 109)⟩,⟨Z1179,(R u53 Z2757 53),(R Z4794 u78 78),(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6518 u46 46),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u57 (R u53 Z3110 53) 57),(R Z5247 u103 103)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z7124 u46 46),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,Z1976,Z3505,(R (R Z5653 u103 103) u106 106)⟩,⟨(R u91 Z961 91),Z2607,Z3841,(R (R Z5788 u106 106) u127 127)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u53 Z2817 53),(R (R (R Z4860 u78 78) u106 106) u109 109),Z6114⟩⟩,⟨⟨⟨Z254,Z6654,Z254,Z254⟩,(R Z1764 u106 106),Z3205,(R (R (R Z5282 u60 60) u107 107) u124 124)⟩,⟨⟨Z599,(R Z7433 u64 64),Z599,Z599⟩,(R u57 Z2086 57),Z3613,Z5694⟩,⟨(R u68 Z1006 68),(R Z2692 u60 60),Z3885,(R (R (R Z5829 u60 60) u109 109) u124 124)⟩,⟨Z1337,Z2892,(R (R Z4881 u78 78) u109 109),(R Z6218 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6330,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1473,(R u57 Z2927 57),(R (R (R Z5139 u86 86) u103 103) u107 107)⟩,⟨⟨(R u4 Z353 4),Z6798,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u68 Z1854 68),Z3352,(R (R Z5372 u103 103) u127 127)⟩,⟨⟨(R u79 Z742 79),(R Z7639 u46 46),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3729,(R (R (R Z5724 u103 103) u107 107) u127 127)⟩,⟨Z1129,(R u117 Z2740 117),(R (R Z4710 u60 60) u124 124),Z5962⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z6446 u64 64),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u32 Z1562 32),(R u57 Z2952 57),(R (R (R Z5180 u60 60) u86 86) u124 124)⟩,⟨⟨(R u65 Z431 65),(R Z6970 u64 64),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1945 u46 46),Z3451,(R Z5540 u103 103)⟩,⟨Z894,(R u112 Z2499 112),Z3803,(R (R Z5759 u106 106) u107 107)⟩,⟨(R u32 Z1184 32),(R u53 Z2761 53),(R (R Z4817 u78 78) u107 107),Z6034⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6546 u30 30),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u65 Z1692 65),(R u121 (R u117 Z3136 117) 121),(R (R Z5259 u103 103) u107 107)⟩,⟨⟨(R u4 Z554 4),(R Z7159 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,Z2030,Z3531,(R (R (R Z5660 u60 60) u103 103) u124 124)⟩,⟨(R u4 Z976 4),Z2634,Z3868,(R Z5802 u107 107)⟩,⟨Z1288,(R u53 Z2822 53),(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),Z6146⟩⟩,⟨⟨⟨(R (R Z280 u78 78) u86 86),(R Z6674 u46 46),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,Z1789,Z3209,(R (R Z5291 u109 109) u127 127)⟩,⟨⟨(R u79 Z639 79),(R Z7457 u46 46),(R u79 Z639 79),(R u79 Z639 79)⟩,Z2151,Z3620,(R (R Z5699 u60 60) u124 124)⟩,⟨(R u68 Z1013 68),(R Z2714 u124 124),(R (R (R Z4177 u60 60) u86 86) u124 124),(R (R (R (R Z5836 u60 60) u109 109) u124 124) u127 127)⟩,⟨(R u91 Z1384 91),Z2903,(R (R (R Z4895 u60 60) u78 78) u124 124),Z6246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6274,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u91 Z1392 91),Z2908,(R (R Z5065 u86 86) u109 109)⟩,⟨⟨(R Z330 u103 103),(R Z6710 u64 64),(R Z330 u103 103),(R Z330 u103 103)⟩,(R u4 Z1825 4),(R Z3237 u47 47),(R (R (R Z5311 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7475 u46 46),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z2215 u47 47),Z3675,(R Z5707 u127 127)⟩,⟨(R u53 Z1032 53),(R u53 Z2721 53),(R (R Z4503 u60 60) u124 124),(R (R (R Z5861 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6354,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1496,(R u121 Z2932 121),(R (R (R Z5147 u86 86) u103 103) u127 127)⟩,⟨⟨(R u68 Z373 68),(R (R Z6844 u30 30) u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1864 68),Z3373,(R (R Z5389 u107 107) u127 127)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z7677 u64 64),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,(R u112 (R u111 Z2485 111) 112),Z3739,(R (R (R Z5744 u60 60) u103 103) u124 124)⟩,⟨Z1160,(R u117 Z2747 117),(R (R (R Z4759 u78 78) u86 86) u107 107),Z5982⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z6478 u46 46),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u91 (R u79 Z1596 79) 91),(R u121 Z2977 121),(R (R (R Z5190 u60 60) u86 86) u124 124)⟩,⟨⟨Z466,(R Z7078 u46 46),Z466,Z466⟩,Z1965,Z3470,(R Z5564 u109 109)⟩,⟨(R Z916 u86 86),(R u121 (R u117 Z2538 117) 121),Z3827,(R (R (R Z5776 u60 60) u106 106) u124 124)⟩,⟨(R (R Z1230 u86 86) u96 96),(R u117 Z2782 117),(R Z4845 u78 78),Z6078⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6614 u46 46),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1712,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z5267 u103 103) u127 127)⟩,⟨⟨(R u4 Z563 4),(R Z7339 u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,Z2053,Z3585,(R (R Z5671 u106 106) u127 127)⟩,⟨(R u4 Z986 4),Z2666,Z3878,(R (R (R Z5811 u60 60) u107 107) u124 124)⟩,⟨Z1325,Z2859,(R (R Z4871 u78 78) u107 107),Z6170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6294,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1422 91),(R u57 Z2914 57),(R (R Z5080 u86 86) u109 109)⟩,⟨⟨(R u4 Z340 4),(R Z6747 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1833 4),Z3327,(R Z5355 u109 109)⟩,⟨⟨(R u79 Z734 79),(R Z7508 u46 46),(R u79 Z734 79),(R u79 Z734 79)⟩,(R (R (R Z2292 u106 106) u107 107) u124 124),Z3691,(R (R (R (R Z5714 u60 60) u103 103) u106 106) u124 124)⟩,⟨(R u117 Z1067 117),(R u53 Z2728 53),(R Z4608 u107 107),(R Z5868 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6382,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),(R u121 Z2938 121),(R (R (R Z5157 u86 86) u107 107) u109 109)⟩,⟨⟨(R u1 Z398 1),(R Z6870 u46 46),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u53 Z1885 53),Z3386,(R (R Z5405 u60 60) u124 124)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z7737 u30 30) u46 46),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,(R u112 (R u111 Z2489 111) 112),Z3776,(R (R (R Z5750 u60 60) u103 103) u124 124)⟩,⟨Z1176,(R u53 Z2754 53),(R Z4787 u78 78),Z6002⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6506,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u32 Z1623 32),(R u57 Z3011 57),(R Z5207 u127 127)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z7094 u64 64),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1973,Z3498,(R (R Z5584 u60 60) u124 124)⟩,⟨(R u91 Z948 91),Z2576,Z3832,(R (R Z5785 u106 106) u127 127)⟩,⟨(R u57 Z1242 57),(R u53 Z2808 53),(R (R (R Z4851 u78 78) u103 103) u109 109),(R Z6098 u64 64)⟩⟩,⟨⟨⟨Z228,(R Z6638 u46 46),Z228,Z228⟩,Z1761,Z3200,(R (R (R Z5274 u60 60) u106 106) u124 124)⟩,⟨⟨(R u68 Z583 68),(R Z7397 u64 64),(R u68 Z583 68),(R u68 Z583 68)⟩,Z2072,Z3594,(R (R Z5679 u107 107) u127 127)⟩,⟨(R u68 Z999 68),Z2678,Z3882,(R Z5823 u109 109)⟩,⟨Z1329,(R Z2880 u64 64),(R (R (R Z4875 u78 78) u107 107) u127 127),Z6206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6310 u30 30),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1470 u30 30),(R u57 Z2920 57),(R (R Z5130 u86 86) u109 109)⟩,⟨⟨(R u4 Z347 4),Z6787,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1838 4),Z3339,(R (R Z5365 u103 103) u109 109)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z7576,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,(R Z2320 u46 46),Z3712,(R (R Z5721 u103 103) u107 107)⟩,⟨Z1099,(R u53 Z2736 53),Z4680,(R (R (R Z5872 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6422,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1553,(R u121 Z2945 121),(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124)⟩,⟨⟨(R u65 Z424 65),Z6902,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1924,Z3425,(R (R (R Z5416 u60 60) u124 124) u127 127)⟩,⟨Z864,(R u112 Z2495 112),Z3799,(R (R Z5755 u106 106) u107 107)⟩,⟨Z1180,(R u53 Z2758 53),(R (R (R Z4796 u60 60) u78 78) u124 124),Z6022⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6526,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u57 (R u53 Z3116 53) 57),(R Z5250 u109 109)⟩,⟨⟨Z546,(R (R Z7133 u30 30) u46 46),Z546,Z546⟩,Z1984,Z3527,(R (R Z5654 u103 103) u107 107)⟩,⟨Z966,Z2608,Z3854,(R (R Z5792 u107 107) u109 109)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u53 Z2818 53),(R (R Z4862 u78 78) u106 106),Z6126⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R Z6658 u46 46),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1782,Z3206,(R Z5283 u107 107)⟩,⟨⟨Z609,(R Z7440 u46 46),Z609,Z609⟩,(R u57 Z2089 57),Z3614,(R (R Z5695 u60 60) u124 124)⟩,⟨(R u68 Z1008 68),Z2693,Z3886,(R (R (R Z5832 u60 60) u109 109) u124 124)⟩,⟨Z1338,Z2895,(R (R (R Z4882 u78 78) u109 109) u127 127),Z6226⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6334 u46 46),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1476,(R u57 Z2928 57),(R (R (R Z5140 u86 86) u103 103) u109 109)⟩,⟨⟨(R u68 Z361 68),Z6823,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u68 Z1857 68),Z3353,(R (R Z5374 u106 106) u109 109)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z7641,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,(R u112 (R u111 Z2481 111) 112),Z3733,(R (R Z5728 u103 103) u109 109)⟩,⟨Z1151,(R u117 Z2741 117),(R (R Z4712 u60 60) u124 124),Z5966⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6450,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1568,(R u57 Z2953 57),(R Z5183 u86 86)⟩,⟨⟨Z436,(R Z6991 u64 64),Z436,Z436⟩,(R Z1948 u46 46),Z3454,(R (R (R Z5548 u60 60) u106 106) u124 124)⟩,⟨(R Z911 u86 86),(R u112 Z2500 112),Z3806,(R (R (R Z5760 u106 106) u107 107) u127 127)⟩,⟨Z1186,(R u53 Z2762 53),(R Z4822 u78 78),Z6042⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z6550 u30 30),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u65 Z1694 65),(R u121 (R u117 Z3149 117) 121),(R (R Z5260 u103 103) u109 109)⟩,⟨⟨(R u4 Z555 4),(R Z7168 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,Z2033,Z3533,(R (R Z5662 u103 103) u127 127)⟩,⟨(R u4 Z978 4),Z2639,Z3873,(R (R (R Z5804 u60 60) u107 107) u124 124)⟩,⟨Z1302,(R u117 Z2833 117),(R (R Z4866 u78 78) u106 106),Z6150⟩⟩,⟨⟨⟨Z291,Z6682,Z291,Z291⟩,(R (R Z1813 u103 103) u107 107),(R (R Z3232 u47 47) u64 64),(R (R Z5300 u60 60) u124 124)⟩,⟨⟨Z653,(R Z7464 u46 46),Z653,Z653⟩,(R Z2161 u46 46),Z3642,(R Z5701 u127 127)⟩,⟨(R u68 Z1015 68),Z2715,(R (R (R Z4178 u60 60) u86 86) u124 124),(R (R Z5837 u109 109) u127 127)⟩,⟨(R u91 Z1388 91),Z2904,(R (R (R Z4898 u60 60) u78 78) u124 124),Z6250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6278 u46 46),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u91 Z1393 91),Z2909,(R (R (R Z5070 u60 60) u86 86) u124 124)⟩,⟨⟨Z334,Z6733,Z334,Z334⟩,(R u4 Z1827 4),(R u112 Z3304 112),(R Z5312 u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7478 u64 64),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z2264 u48 48),Z3677,(R (R (R Z5708 u103 103) u106 106) u107 107)⟩,⟨(R u53 Z1038 53),(R u53 Z2724 53),(R (R (R Z4542 u60 60) u103 103) u124 124),(R Z5862 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6358,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1498,(R u121 Z2933 121),(R (R (R Z5149 u86 86) u106 106) u109 109)⟩,⟨⟨(R u68 Z379 68),(R (R Z6847 u30 30) u64 64),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1871,Z3375,(R Z5393 u109 109)⟩,⟨⟨(R u79 Z752 79),(R (R Z7684 u46 46) u64 64),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u112 (R u111 Z2486 111) 112),Z3741,(R Z5745 u103 103)⟩,⟨Z1161,(R u117 Z2748 117),(R (R Z4764 u78 78) u86 86),Z5986⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6486,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u32 Z1611 32),(R u121 Z2979 121),(R (R (R (R Z5191 u60 60) u86 86) u124 124) u127 127)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z7081 u64 64),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1968,Z3471,(R (R Z5574 u60 60) u124 124)⟩,⟨(R Z938 u27 27),(R u121 (R u117 Z2544 117) 121),Z3829,(R (R (R Z5780 u60 60) u106 106) u124 124)⟩,⟨(R (R Z1232 u86 86) u96 96),(R u117 Z2784 117),(R (R (R Z4846 u60 60) u78 78) u124 124),Z6082⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z6626 u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1729,(R (R Z3183 u30 30) u46 46),(R (R Z5268 u106 106) u107 107)⟩,⟨⟨(R u4 Z564 4),(R Z7342 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z2055 u48 48),Z3589,(R (R Z5672 u107 107) u109 109)⟩,⟨(R u4 Z987 4),Z2667,Z3879,(R (R (R Z5814 u60 60) u107 107) u124 124)⟩,⟨Z1326,Z2869,(R (R Z4872 u78 78) u107 107),Z6174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6298,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1446 u96 96) u124 124),(R u57 Z2916 57),(R (R Z5087 u86 86) u127 127)⟩,⟨⟨(R u4 Z341 4),(R Z6775 u46 46),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1834 4),Z3331,(R Z5362 u127 127)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z7522 u30 30),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,(R (R Z2316 u46 46) u47 47),Z3694,(R (R (R Z5716 u103 103) u106 106) u127 127)⟩,⟨(R u117 Z1069 117),(R u53 Z2729 53),(R (R (R Z4609 u60 60) u107 107) u124 124),(R (R Z5869 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6386 u46 46),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R (R Z1548 u86 86) u96 96),(R u121 Z2939 121),(R (R (R (R Z5162 u60 60) u86 86) u107 107) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z6873 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u117 Z1903 117),Z3412,(R Z5407 u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z7740 u30 30) u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u112 (R u111 Z2490 111) 112),Z3778,(R (R (R (R Z5751 u60 60) u103 103) u124 124) u127 127)⟩,⟨Z1177,(R u53 Z2755 53),(R (R Z4789 u78 78) u106 106),Z6006⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6510,(R u68 Z170 68),(R u68 Z170 68)⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R u57 Z3013 57),(R Z5224 u103 103)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z7114 u46 46),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,Z1974,Z3500,(R (R (R Z5585 u60 60) u124 124) u127 127)⟩,⟨(R u91 Z954 91),Z2582,Z3835,(R (R (R Z5786 u60 60) u106 106) u124 124)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u53 Z2809 53),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),Z6106⟩⟩,⟨⟨⟨Z248,Z6646,Z248,Z248⟩,(R Z1762 u106 106),Z3203,(R (R Z5276 u106 106) u127 127)⟩,⟨⟨(R u68 Z586 68),Z7428,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u112 Z2076 112),Z3595,(R (R (R Z5684 u60 60) u109 109) u124 124)⟩,⟨(R u68 Z1002 68),Z2679,Z3883,(R (R (R Z5825 u60 60) u109 109) u124 124)⟩,⟨Z1331,(R Z2881 u64 64),(R (R Z4879 u78 78) u109 109),Z6210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6322,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1471 u30 30),(R u57 Z2921 57),(R (R Z5137 u86 86) u127 127)⟩,⟨⟨(R u4 Z351 4),(R Z6789 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u68 Z1848 68),Z3341,(R Z5369 u103 103)⟩,⟨⟨(R u79 Z739 79),Z7586,(R u79 Z739 79),(R u79 Z739 79)⟩,(R Z2321 u47 47),Z3719,(R (R (R (R Z5722 u60 60) u103 103) u107 107) u124 124)⟩,⟨(R Z1100 u30 30),(R u117 Z2737 117),(R (R Z4682 u60 60) u124 124),Z5954⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6434 u46 46),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u32 Z1555 32),Z2946,(R (R (R Z5171 u86 86) u109 109) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z6916 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1928,Z3427,(R (R Z5529 u60 60) u124 124)⟩,⟨Z882,(R u112 Z2496 112),Z3800,(R (R Z5757 u106 106) u107 107)⟩,⟨Z1181,(R u53 Z2759 53),(R (R Z4815 u78 78) u103 103),(R Z6026 u64 64)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6530 u64 64),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u1 Z1663 1),(R u57 (R u53 Z3122 53) 57),(R Z5257 u127 127)⟩,⟨⟨(R u4 Z548 4),(R (R Z7136 u30 30) u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1998 u47 47),Z3528,(R (R Z5655 u103 103) u109 109)⟩,⟨Z970,Z2611,Z3861,(R (R (R (R Z5793 u60 60) u107 107) u109 109) u124 124)⟩,⟨(R u121 Z1279 121),(R u53 Z2820 53),(R (R Z4863 u78 78) u106 106),(R Z6130 u30 30)⟩⟩,⟨⟨⟨(R Z277 u86 86),Z6666,(R Z277 u86 86),(R Z277 u86 86)⟩,Z1787,Z3207,(R Z5288 u109 109)⟩,⟨⟨Z619,(R (R Z7449 u30 30) u46 46),Z619,Z619⟩,(R u57 Z2095 57),Z3615,(R Z5697 u127 127)⟩,⟨(R u68 Z1010 68),Z2696,(R Z4031 u78 78),(R (R Z5834 u109 109) u127 127)⟩,⟨Z1339,Z2898,(R (R (R Z4891 u60 60) u78 78) u124 124),Z6234⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6342,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1479,(R u57 Z2929 57),(R (R Z5144 u86 86) u103 103)⟩,⟨⟨(R u68 Z366 68),(R Z6825 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u68 Z1859 68),Z3355,(R (R (R Z5379 u60 60) u106 106) u124 124)⟩,⟨⟨(R u79 Z745 79),(R (R Z7648 u30 30) u46 46),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u112 (R u111 Z2482 111) 112),Z3735,(R (R (R (R Z5729 u60 60) u103 103) u109 109) u124 124)⟩,⟨Z1153,(R u117 Z2742 117),(R (R Z4722 u60 60) u124 124),Z5970⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z6454 u30 30),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u91 Z1590 91),(R u57 Z2954 57),(R (R Z5186 u86 86) u127 127)⟩,⟨⟨Z440,(R Z7008 u64 64),Z440,Z440⟩,(R Z1949 u46 46),Z3456,(R (R (R Z5556 u60 60) u107 107) u124 124)⟩,⟨(R Z913 u86 86),(R u112 Z2506 112),Z3809,(R (R Z5764 u106 106) u109 109)⟩,⟨(R u32 Z1191 32),(R u53 Z2763 53),(R (R (R Z4823 u60 60) u78 78) u124 124),Z6046⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6554 u30 30) u46 46),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u65 Z1698 65),(R (R Z3179 u46 46) u64 64),(R Z5264 u103 103)⟩,⟨⟨(R u4 Z557 4),(R (R Z7169 u46 46) u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,Z2036,Z3534,(R (R Z5663 u106 106) u107 107)⟩,⟨(R u4 Z980 4),Z2648,Z3874,(R (R Z5806 u107 107) u127 127)⟩,⟨(R Z1311 u30 30),(R u117 Z2836 117),(R (R (R Z4867 u78 78) u106 106) u127 127),(R Z6154 u46 46)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R Z6686 u64 64),(R Z302 u15 15),(R Z302 u15 15)⟩,(R Z1814 u103 103),(R Z3233 u64 64),(R (R Z5307 u60 60) u124 124)⟩,⟨⟨Z654,Z7468,Z654,Z654⟩,Z2198,Z3651,(R (R Z5702 u60 60) u124 124)⟩,⟨(R u68 Z1016 68),(R Z2716 u124 124),(R (R (R Z4179 u60 60) u86 86) u124 124),(R (R Z5854 u60 60) u124 124)⟩,⟨(R u91 Z1389 91),Z2905,(R (R Z4900 u78 78) u127 127),(R Z6254 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14217 ok14217)
