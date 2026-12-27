import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s17584 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 102266258800686) (lf 548869) (lf 548869)) (node (lf 11879702697) (lf 17180033036) (lf 11879702697) (lf 11879702697)) (lf 1876195) (lf 3350935)) (node (node (lf 1646761) (lf 113262180548666) (lf 1646761) (lf 1646761)) (node (lf 140200551866527) (lf 999881587628425238) (lf 140200551866527) (lf 140200551866527)) (lf 1941733) (lf 3408255)) (node (node (lf 1302675) (lf 139654889193596) (lf 1302675) (lf 1302675)) (node (lf 8043708269824413548682) (lf 7674737355146901635140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8389566565) (lf 927843786880041018)) (node (node (lf 3825606697) (lf 124806381305888) (lf 3825606697) (lf 3825606697)) (lf 52232641372183) (lf 9445881521099734106302) (lf 1026940570734198874))) (node (node (node (lf 1335431) (lf 12080037940) (lf 1335431) (lf 1335431)) (node (lf 33538930286613) (lf 1153011674090078222) (lf 33538930286613) (lf 33538930286613)) (lf 57731273252903) (lf 3178841)) (node (node (lf 7600770206283894702214) (lf 117661435084876) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97926681079912863791333380) (lf 6789149506826970382372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2089199) (lf 10604306516)) (node (node (lf 14966841503) (lf 1144052852273938516) (lf 14966841503) (lf 14966841503)) (lf 52232238784527) (lf 8121147447) (lf 15301910628)) (node (node (lf 11611234443) (lf 124805576097828) (lf 11611234443) (lf 11611234443)) (lf 8120868937) (lf 3227913) (lf 1144039658738401380))) (node (node (node (lf 122887) (lf 1026919677798547508) (lf 122887) (lf 122887)) (node (lf 93696104730988573316399126) (lf 17180131348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 66527500738633) (lf 3506533)) (node (node (lf 1543675923) (lf 14630469716) (lf 1543675923) (lf 1543675923)) (node (lf 127008023060679) (lf 7674674288259443916838) (lf 127008023060679) (lf 127008023060679)) (lf 140753462198480) (lf 981880385338818606)) (node (node (lf 8338730055520019054755) (lf 124805710135308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8781650092566125265038) (lf 140754200477940) (lf 1035940073541779532)) (node (node (lf 129754184655018) (lf 140749300523056) (lf 129754184655018) (lf 129754184655018)) (lf 1826911) (lf 3293461) (lf 14631026778))) (node (node (node (lf 598041) (lf 16643981366) (lf 598041) (lf 598041)) (node (lf 11585104750433446281258) (lf 7674593214670058078230) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1941731) (lf 3506547)) (node (node (lf 711652314142883974) (lf 136354072559706) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7047094345) (lf 7674701319752812838968) (lf 7047094345) (lf 7047094345)) (lf 2007267) (lf 113258623778870)) (node (node (lf 56628540203047) (lf 124805575901204) (lf 56628540203047) (lf 56628540203047)) (lf 1728595) (lf 14020088513050675347516) (lf 125353386082388)) (node (node (lf 131404458762415) (lf 1022425980218163268) (lf 131404458762415) (lf 131404458762415)) (lf 140202699612319) (lf 3457327) (lf 113261241024556)))) (node (node (node (node (lf 548871) (lf 113261375242286) (lf 548871) (lf 548871)) (node (lf 797232803100295312) (lf 828752495148040204) (lf 797232803100295312) (lf 797232803100295312)) (lf 1876069) (lf 3162439)) (node (node (lf 1171595) (lf 12483035194) (lf 1171595) (lf 1171595)) (node (lf 139650796044446) (lf 140749836845088) (lf 139650796044446) (lf 139650796044446)) (lf 16980484325) (lf 3539327)) (node (node (lf 1532051) (lf 8043744299713359953998) (lf 1532051) (lf 1532051)) (node (lf 59928820162629) (lf 1153035866970128452) (lf 59928820162629) (lf 59928820162629)) (lf 7852564533) (lf 1144016568994218042)) (node (node (lf 11879653543) (lf 138001460477984) (lf 11879653543) (lf 11879653543)) (lf 135804116066455) (lf 17249067261) (lf 1135026961925505114))) (node (node (node (lf 1597579) (lf 12080283700) (lf 1597579) (lf 1597579)) (node (lf 93091568025196665124454420) (lf 140747018305550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 108203214782563297027211302) (lf 3342681)) (node (node (lf 2214731791) (lf 126457528238156) (lf 2214731791) (lf 2214731791)) (node (lf 918844288368394372) (lf 792723698397610020) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040911055) (lf 136350046150776)) (node (node (lf 999903581552427150) (lf 9150621006130030886998) (lf 999903581552427150) (lf 999903581552427150)) (lf 114912858300615) (lf 7986798679) (lf 15436144742)) (node (node (lf 12550758563) (lf 1022418281623388198) (lf 12550758563) (lf 12550758563)) (lf 1794139) (lf 3195149) (lf 1144052852877934716))) (node (node (node (lf 1171591) (lf 9372080995515052818484) (lf 1171591) (lf 1171591)) (node (lf 11511308765289616048152) (lf 855775192826560532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 13282196222757233557544) (lf 3228009)) (node (node (lf 12013723795) (lf 16643981396) (lf 12013723795) (lf 12013723795)) (node (lf 7896134315035445444742) (lf 1153025969352065062) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140753461969072) (lf 12080685108)) (node (node (lf 88255274414891845003001860) (lf 124807723646988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 53331750412361) (lf 140754200477880) (lf 963883579015348302)) (node (node (lf 34637904994343) (lf 1022424879901212728) (lf 34637904994343) (lf 34637904994343)) (lf 53332690001999) (lf 3227927) (lf 16644292728))) (node (node (node (lf 1187975) (lf 1135020364117164086) (lf 1187975) (lf 1187975)) (node (lf 33539064504365) (lf 1153018271696814102) (lf 33539064504365) (lf 33539064504365)) (lf 1958091) (lf 3449251)) (node (node (lf 963857191810515078) (lf 15435874400) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14027399365) (lf 140750642249788) (lf 14027399365) (lf 14027399365)) (lf 2023651) (lf 117656670355510)) (node (node (lf 8486285992611741450374) (lf 124807723646996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14698602707) (lf 1153060609606975724) (lf 138547525812308)) (node (node (lf 131403384938639) (lf 1022431477910601798) (lf 131403384938639) (lf 131403384938639)) (lf 140202699514015) (lf 3424565) (lf 125355869110316)))) (node (node (node (node (lf 286739) (lf 11677728814) (lf 286739) (lf 286739)) (node (lf 12550840499) (lf 140750776483852) (lf 12550840499) (lf 12550840499)) (lf 107598678076771388835266596) (lf 3457357)) (node (node (lf 9887797105876965343236) (lf 138550948364346) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 13356277955) (lf 17180360736) (lf 13356277955) (lf 13356277955)) (lf 15906480301) (lf 136348502523909)) (node (node (lf 1794235) (lf 9371927887421373104206) (lf 1794235) (lf 1794235)) (node (lf 12249124496039062568972) (lf 1153043563685855302) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16712114357) (lf 13825531982)) (node (node (lf 12416589993) (lf 138002668584992) (lf 12416589993) (lf 12416589993)) (lf 1108003719927611542) (lf 3195139) (lf 136347495694343))) (node (node (node (lf 7158066364012550996100) (lf 125356405981236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098979476296319140) (lf 1153029266276384782) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1108016365720846502) (lf 3473755)) (node (node (lf 3288473613) (lf 13825114190) (lf 3288473613) (lf 3288473613)) (node (lf 1026932878649892996) (lf 140748494700580) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040714415) (lf 94567060373548)) (node (node (lf 1297089471455625232) (lf 9372081016405773746266) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 122609573945487) (lf 16712130791) (lf 16912523388)) (node (node (lf 24741897609229) (lf 1022431475763118118) (lf 24741897609229) (lf 24741897609229)) (lf 1558312547387064394) (lf 3326221) (lf 1294390))) (node (node (node (lf 57349) (lf 13690830902) (lf 57349) (lf 57349)) (node (lf 136351858458792) (lf 140750239547412) (lf 136351858458792) (lf 136351858458792)) (lf 892971) (lf 3457387)) (node (node (lf 83418980840614172431630340) (lf 14362083414) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4899528773) (lf 1153022671488221232) (lf 4899528773) (lf 4899528773)) (lf 958547) (lf 1026919680147488820)) (node (node (lf 99517413531813) (lf 15234564108) (lf 99517413531813) (lf 99517413531813)) (lf 12396644407632502259728) (lf 1007707) (lf 1117005966346223694)) (node (node (lf 34637770711055) (lf 140752723574840) (lf 34637770711055) (lf 34637770711055)) (lf 69825364451415) (lf 3211553) (lf 10603987028))) (node (node (node (lf 1187973) (lf 1135024762163740726) (lf 1187973) (lf 1187973)) (node (lf 1423205656064065580) (lf 7674701301061115166742) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 1663147) (lf 3391869)) (node (node (lf 204823) (lf 126459138850916) (lf 204823) (lf 204823)) (node (lf 6107553867) (lf 140752387293244) (lf 6107553867) (lf 6107553867)) (lf 1859795) (lf 126452763508790)) (node (node (lf 1384489) (lf 124804636344342) (lf 1384489) (lf 1384489)) (lf 5704933397) (lf 14093884496544902398014) (lf 1026938369496236039)) (node (node (lf 8781505959783715618958) (lf 1130525566220091472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1144036915530023070) (lf 3277113) (lf 139649520484396)))) (node (node (node (node (lf 1335429) (lf 139649654702126) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 140747017977870) (lf 12550824083) (lf 12550824083)) (lf 1062975421309026468) (lf 3244369)) (node (node (lf 113810124972175) (lf 1144016568389992506) (lf 113810124972175) (lf 113810124972175)) (node (lf 8338874188302428700867) (lf 140750642249760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8523735119) (lf 1294343)) (node (node (lf 12819095703) (lf 126450683084884) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 140752387375198) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 14362402902)) (node (node (lf 3959808043) (lf 17181728800) (lf 3959808043) (lf 3959808043)) (lf 8120885333) (lf 3514795) (lf 1035953267681312868))) (node (node (node (lf 565253) (lf 918833285667848244) (lf 565253) (lf 565253)) (node (lf 34638441930775) (lf 140747018665998) (lf 34638441930775) (lf 34638441930775)) (lf 66527500755045) (lf 3514795)) (node (node (lf 11879456911) (lf 136353267253326) (lf 11879456911) (lf 11879456911)) (node (lf 98530627489893313900199942) (lf 1153035864822644772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17248919761) (lf 11678031918)) (node (node (lf 12013838499) (lf 15233875980) (lf 12013838499) (lf 12013838499)) (lf 8781650092566125297862) (lf 16577781975) (lf 927853682484691020)) (node (node (lf 33538124849165) (lf 124806381404208) (lf 33538124849165) (lf 33538124849165)) (lf 1794253) (lf 3260687) (lf 13691502668))) (node (node (node (lf 598023) (lf 14630469686) (lf 598023) (lf 598023)) (node (lf 1116994424494424216) (lf 140751447654420) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 811083) (lf 3359091)) (node (node (lf 10256777027746147745798) (lf 139652339056726) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5436416069) (lf 1153030368069730352) (lf 5436416069) (lf 5436416069)) (lf 811091) (lf 102263507337270)) (node (node (lf 8412490009117514285188) (lf 1022431474152505358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027448521) (lf 2056411) (lf 119855827861588)) (node (node (lf 105015240155307) (lf 17181728828) (lf 105015240155307) (lf 105015240155307)) (lf 140202699612375) (lf 3260709) (lf 98967589650476))) (node (node (node (lf 1253521) (lf 1117019159478976566) (lf 1253521) (lf 1253521)) (node (lf 69823216705583) (lf 8191246163922941165590) (lf 69823216705583) (lf 69823216705583)) (lf 7315693613) (lf 3506557)) (node (node (lf 3825475609) (lf 136354877866086) (lf 3825475609) (lf 3825475609)) (node (lf 13758980235) (lf 8191291221909447508030) (lf 13758980235) (lf 13758980235)) (lf 8389599349) (lf 138547525812278)) (node (node (lf 7046766631) (lf 1130525562327777302) (lf 7046766631) (lf 7046766631)) (lf 1761367) (lf 141304358953151) (lf 1117010364392734806)) (node (node (lf 11215841098488869093392) (lf 17181728872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510223393) (lf 3473723) (lf 95663149203502))))) (node (node (node (node (node (lf 90119) (lf 8043618181331607306286) (lf 90119) (lf 90119)) (node (lf 11879702673) (lf 999881586956746764) (lf 11879702673) (lf 11879702673)) (lf 1892579) (lf 3547567)) (node (node (lf 7379454317793767374980) (lf 12482936890) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 140200551768223) (lf 1153043560464629782) (lf 140200551768223) (lf 140200551768223)) (lf 2072813) (lf 3441023)) (node (node (lf 1302667) (lf 1026932871938179148) (lf 1302667) (lf 1302667)) (node (lf 1679437) (lf 8191246189211708604484) (lf 1679437) (lf 1679437)) (lf 8389566549) (lf 102263641767994)) (node (node (lf 7046832169) (lf 124806918242336) (lf 7046832169) (lf 7046832169)) (lf 118211661586583) (lf 9445881521099197104318) (lf 1026940570868416602))) (node (node (node (lf 1597575) (lf 102266661453876) (lf 1597575) (lf 1597575)) (node (lf 31339638464533) (lf 1153012773601722382) (lf 31339638464533) (lf 31339638464533)) (lf 65427854647335) (lf 3211609)) (node (node (lf 7600842263877932630150) (lf 119860458373196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97926681115941660810297348) (lf 7010510435711887654948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958095) (lf 117658348478550)) (node (node (lf 105014031999119) (lf 981902372954128470) (lf 105014031999119) (lf 105014031999119)) (lf 43435743043599) (lf 8523800679) (lf 15301927012)) (node (node (lf 11745452195) (lf 1022424878559035428) (lf 11745452195) (lf 11745452195)) (lf 12691792315561036808216) (lf 3260681) (lf 1117019160485757030))) (node (node (node (lf 188423) (lf 1144013269855010868) (lf 188423) (lf 188423)) (node (lf 1515577) (lf 792723697592205332) (lf 1515577) (lf 1515577)) (lf 66527500738601) (lf 3408231)) (node (node (lf 3422724115) (lf 786516) (lf 3422724115) (lf 3422724115)) (node (lf 118211393151171) (lf 828753597881057318) (lf 118211393151171) (lf 118211393151171)) (lf 140753462198448) (lf 1116988374160179246)) (node (node (lf 1351717) (lf 124806381305868) (lf 1351717) (lf 1351717)) (lf 8781650092016033906830) (lf 1153058410315284664) (lf 1117004866700378188)) (node (node (lf 129753983303844) (lf 140754334122032) (lf 129753983303844) (lf 129753983303844)) (lf 53332690034775) (lf 3326229) (lf 1294432))) (node (node (node (lf 598057) (lf 16912449590) (lf 598057) (lf 598057)) (node (lf 11585104751532957909034) (lf 8191102048734865047574) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1941707) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 138553095848026) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 860233) (lf 1153030368606601272) (lf 860233) (lf 860233)) (lf 2007251) (lf 113254932594695)) (node (node (lf 88859811120685952419553286) (lf 124805710135316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5839167571) (lf 1711436586065756220) (lf 126452897726548)) (node (node (lf 131403519221903) (lf 1022431477776384068) (lf 131403519221903) (lf 131403519221903)) (lf 140202699579599) (lf 3211569) (lf 11543412780)))) (node (node (node (node (lf 155659) (lf 11677630510) (lf 155659) (lf 155659)) (node (lf 3691421747) (lf 140749299908620) (lf 3691421747) (lf 3691421747)) (lf 57731139018789) (lf 3260743)) (node (node (lf 11476787339) (lf 125356808634426) (lf 11476787339) (lf 11476787339)) (node (lf 139650795946142) (lf 104457765879840) (lf 139650795946142) (lf 139650795946142)) (lf 15906676941) (lf 8925921287)) (node (node (lf 1794195) (lf 963883576398102606) (lf 1794195) (lf 1794195)) (node (lf 44535388872717) (lf 1153043563551637572) (lf 44535388872717) (lf 44535388872717)) (lf 7852433461) (lf 13691297868)) (node (node (lf 12416524455) (lf 124807723647008) (lf 12416524455) (lf 12416524455)) (lf 1108007568553951430) (lf 17249067257) (lf 1144034161180262490))) (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (node (lf 134702591025317) (lf 7305793436785970806798) (lf 134702591025317) (lf 134702591025317)) (lf 131407143297191) (lf 3359067)) (node (node (lf 3288473615) (lf 136353133035596) (lf 3288473615) (lf 3288473615)) (node (lf 8412634141899923931268) (lf 1153018272636338212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911023) (lf 138549069406332)) (node (node (lf 158331889188880) (lf 9298276023513268551766) (lf 158331889188880) (lf 158331889188880)) (lf 122609573945547) (lf 7986798647) (lf 16644087928)) (node (node (lf 12550758539) (lf 124805710315558) (lf 12550758539) (lf 12550758539)) (lf 12765696389844703002698) (lf 3244301) (lf 11544018988))) (node (node (node (lf 1237127) (lf 12482723894) (lf 1237127) (lf 1237127)) (node (lf 136901614280873) (lf 140749299908628) (lf 136901614280873) (lf 136901614280873)) (lf 909421) (lf 3309929)) (node (node (lf 14161207443) (lf 16912449620) (lf 14161207443) (lf 14161207443)) (node (lf 8486430125394151096454) (lf 1153030367398641702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140753327751344) (lf 12080021511)) (node (node (lf 125905424130211) (lf 124807857881100) (lf 125905424130211) (lf 125905424130211)) (lf 53331750412305) (lf 140754200461496) (lf 981897977524863054)) (node (node (lf 26941189316623) (lf 1022425979412856888) (lf 26941189316623) (lf 26941189316623)) (lf 69825498701911) (lf 3277079) (lf 16912728188))) (node (node (node (lf 1253511) (lf 117653516222518) (lf 1253511) (lf 1253511)) (node (lf 68723570860085) (lf 7674674279463350894614) (lf 68723570860085) (lf 68723570860085)) (lf 1958059) (lf 3187075)) (node (node (lf 1677910037) (lf 16643981408) (lf 1677910037) (lf 1677910037)) (node (lf 1663051) (lf 140750776483900) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 117656804573238)) (node (node (lf 1035920284480454790) (lf 124808529051668) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14430134467) (lf 2089087) (lf 139647037456468)) (node (node (lf 8781505959783715651750) (lf 124807858159686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1144036915530088654) (lf 3424567) (lf 126455380754476)))) (node (node (node (node (lf 548883) (lf 126455514972206) (lf 548883) (lf 548883)) (node (lf 12148170915) (lf 140751447654412) (lf 12148170915) (lf 12148170915)) (lf 134705543946405) (lf 3490125)) (node (node (lf 9887797121270329483268) (lf 139650460008506) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 13624713411) (lf 936853181466918944) (lf 13624713411) (lf 13624713411)) (lf 8523735143) (lf 139646903238663)) (node (node (lf 12550660243) (lf 1144027563506270286) (lf 12550660243) (lf 12550660243)) (node (lf 14027432139) (lf 140750776762438) (lf 14027432139) (lf 14027432139)) (lf 16980549861) (lf 1089620)) (node (node (lf 1400875) (lf 124809468690464) (lf 1400875) (lf 1400875)) (lf 1108007568553853078) (lf 3227907) (lf 138547525812320))) (node (node (node (lf 106501) (lf 136351522422836) (lf 106501) (lf 106501)) (node (lf 134152566751396) (lf 1153030365788028942) (lf 134152566751396) (lf 134152566751396)) (lf 1071983720075411622) (lf 3490139)) (node (node (lf 5435957261) (lf 117661569302606) (lf 5435957261) (lf 5435957261)) (node (lf 1630279) (lf 1153025969217847332) (lf 1630279) (lf 1630279)) (lf 17248936145) (lf 1026915279751708679)) (node (node (lf 2617548835) (lf 9372081032898448162936) (lf 2617548835) (lf 2617548835)) (lf 122609439695047) (lf 16712130775) (lf 16912539772)) (node (node (lf 33538393350181) (lf 124805710676006) (lf 33538393350181) (lf 33538393350181)) (lf 14967070931) (lf 3162383) (lf 136350046027830))) (node (node (node (lf 139271) (lf 13825065014) (lf 139271) (lf 139271)) (node (lf 136351858458776) (lf 999907975236206612) (lf 136351858458776) (lf 136351858458776)) (lf 909411) (lf 3506539)) (node (node (lf 10182981059645284720644) (lf 126458199326806) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 5436416071) (lf 140749300006960) (lf 5436416071) (lf 5436416071)) (lf 958515) (lf 1035926877187244039)) (node (node (lf 125905692598437) (lf 17181728780) (lf 125905692598437) (lf 125905692598437)) (lf 12396644407632368042000) (lf 1007675) (lf 1135020364855738446)) (node (node (lf 91277957943850287122169894) (lf 124807723647036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825364451407) (lf 3244321) (lf 136350046027860))) (node (node (node (lf 1253509) (lf 1135026961187029046) (lf 1253509) (lf 1253509)) (node (lf 1564735) (lf 8191210135125922136086) (lf 1564735) (lf 1564735)) (lf 9224444023323630321834) (lf 3416479)) (node (node (lf 2214797333) (lf 136354743648356) (lf 2214797333) (lf 2214797333)) (node (lf 13893214411) (lf 17180721212) (lf 13893214411) (lf 13893214411)) (lf 1859763) (lf 126452897726518)) (node (node (lf 2751782949) (lf 1022424877619511318) (lf 2751782949) (lf 2751782949)) (lf 46734814781461) (lf 14093884496544365527102) (lf 1026938371845161046)) (node (node (lf 8781505959233624260750) (lf 124808529248336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1144036915261587614) (lf 3359035) (lf 9150503889449974857772)))) (node (node (node (node (lf 1597573) (lf 8486430111093989425198) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 8191029986742780477454) (lf 1482805) (lf 1482805)) (lf 1099004218327990436) (lf 3260753)) (node (node (lf 113810124955787) (lf 9372080998813587701818) (lf 113810124955787) (lf 113810124955787)) (node (lf 1613893) (lf 140750776483872) (lf 1613893) (lf 1613893)) (lf 8523735087) (lf 1294471)) (node (node (lf 14966579351) (lf 138546787385428) (lf 14966579351) (lf 14966579351)) (lf 44535523139599) (lf 8523817079) (lf 14630821978)) (node (node (lf 11745468587) (lf 1022408385884373028) (lf 11745468587) (lf 11745468587)) (lf 8120967255) (lf 3383707) (lf 1117018059967332359))) (node (node (node (lf 1351813) (lf 9371864822732938641460) (lf 1351813) (lf 1351813)) (node (lf 31339772698647) (lf 82465519747092) (lf 31339772698647) (lf 31339772698647)) (lf 57731273498697) (lf 3375461)) (node (node (lf 14026940559) (lf 138552290541646) (lf 14026940559) (lf 14026940559)) (node (lf 98531217785703672605851654) (lf 1153018272770555942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17248919729) (lf 11678048302)) (node (node (lf 11476983971) (lf 124804636262412) (lf 11476983971) (lf 11476983971)) (lf 8191291231262545068174) (lf 2039929) (lf 112159246417996)) (node (node (lf 96768634470564) (lf 1022424879364341808) (lf 96768634470564) (lf 96768634470564)) (lf 2072795) (lf 3195157) (lf 13825720398))) (node (node (node (lf 335889) (lf 786486) (lf 335889) (lf 335889)) (node (lf 1531963) (lf 140752387293204) (lf 1531963) (lf 1531963)) (lf 614443) (lf 3391859)) (node (node (lf 118207768879251) (lf 14630518874) (lf 118207768879251) (lf 118207768879251)) (node (lf 598085) (lf 1153035865627951152) (lf 598085) (lf 598085)) (lf 111830139851395718072385586) (lf 1089590)) (node (node (lf 8412526037914533249156) (lf 140752723230734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14027432137) (lf 2056379) (lf 8926265428)) (node (node (lf 97318524510351) (lf 1022424880303865918) (lf 97318524510351) (lf 97318524510351)) (lf 122610245099679) (lf 3309861) (lf 11543167020))) (node (node (node (lf 1384593) (lf 1135033558256894006) (lf 1384593) (lf 1384593)) (node (lf 69823216672815) (lf 1153030366324899862) (lf 69823216672815) (lf 69823216672815)) (lf 8389501005) (lf 3539325)) (node (node (lf 270361) (lf 138553901154406) (lf 270361) (lf 270361)) (node (lf 13893198019) (lf 1153035866567475262) (lf 13893198019) (lf 13893198019)) (lf 8121131109) (lf 12483338298)) (node (node (lf 3288670245) (lf 124804636934166) (lf 3288670245) (lf 3288670245)) (lf 6376054855) (lf 141304358756543) (lf 1135024762902249558)) (node (node (lf 1369121227842846736) (lf 17181925480) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1859683) (lf 3522875) (lf 981880382318624814))))) (node (node (node (node (node (lf 155655) (lf 837765194645454894) (lf 155655) (lf 155655)) (node (lf 11879686313) (lf 140747554865164) (lf 11879686313) (lf 11879686313)) (lf 1859779) (lf 3227973)) (node (node (lf 1006739467) (lf 117660227125306) (lf 1006739467) (lf 1006739467)) (node (lf 105015844126878) (lf 140747555536918) (lf 105015844126878) (lf 105015844126878)) (lf 1941709) (lf 3473791)) (node (node (lf 1532063) (lf 9150621000632472748108) (lf 1532063) (lf 1532063)) (node (lf 44535388921925) (lf 1153030369411907652) (lf 44535388921925) (lf 44535388921925)) (lf 8389566517) (lf 963872583899070522)) (node (node (lf 7046897705) (lf 15234203680) (lf 7046897705) (lf 7046897705)) (lf 122609976533143) (lf 9408965512754617893054) (lf 1035947770123173978))) (node (node (node (lf 1204363) (lf 112162266251316) (lf 1204363) (lf 1204363)) (node (lf 33538661720085) (lf 1153018271159943182) (lf 33538661720085) (lf 33538661720085)) (lf 108203214782563847118798918) (lf 3227993)) (node (node (lf 7600842271574514024582) (lf 13690994764) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97926681115943860034904068) (lf 1153012775078117412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1958063) (lf 119857371734106)) (node (node (lf 122608365592727) (lf 9371927891819419615318) (lf 122608365592727) (lf 122608365592727)) (lf 52232104501263) (lf 8523800663) (lf 15435874309)) (node (node (lf 12550791339) (lf 124805576458276) (lf 12550791339) (lf 12550791339)) (lf 12691900401952093700120) (lf 3293449) (lf 1135033558995271782))) (node (node (node (lf 319495) (lf 9371909858729212428340) (lf 319495) (lf 319495)) (node (lf 66524279136309) (lf 882795691481792532) (lf 66524279136309) (lf 66524279136309)) (lf 108807751456828358694338600) (lf 3424615)) (node (node (lf 5570207763) (lf 15301640276) (lf 5570207763) (lf 5570207763)) (node (lf 127008023044291) (lf 7231979452087373643814) (lf 127008023044291) (lf 127008023044291)) (lf 130857723101360) (lf 1135002772669693998)) (node (node (lf 55528894341157) (lf 124806918242316) (lf 55528894341157) (lf 55528894341157)) (lf 1712209) (lf 1153058410315284664) (lf 1135019265344110668)) (node (node (lf 129754184655012) (lf 124806918275128) (lf 129754184655012) (lf 129754184655012)) (lf 53332690034767) (lf 3162391) (lf 15302115428))) (node (node (node (lf 79791760605869320014184452) (lf 17046683702) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819325099) (lf 1153012774138593302) (lf 12819325099) (lf 12819325099)) (lf 1941675) (lf 3375481)) (node (node (lf 963853893275631750) (lf 139652607492186) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13490512069) (lf 1153035866164822072) (lf 13490512069) (lf 13490512069)) (lf 2007219) (lf 113258757996598)) (node (node (lf 127005338427555) (lf 124806918242324) (lf 127005338427555) (lf 127005338427555)) (lf 6107603027) (lf 1711436586065690684) (lf 136347495596039)) (node (node (lf 96218744414351) (lf 124807723941956) (lf 96218744414351) (lf 96218744414351)) (lf 122609976598687) (lf 3260721) (lf 119858310889516)))) (node (node (node (node (lf 286731) (lf 117659421818926) (lf 286731) (lf 286731)) (node (lf 3959857203) (lf 17180360716) (lf 3959857203) (lf 3959857203)) (lf 107598678076773038304280644) (lf 3342663)) (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (node (lf 1597507) (lf 114354578489376) (lf 1597507) (lf 1597507)) (lf 15906676909) (lf 113258623778823)) (node (node (lf 1532043) (lf 9371909873022863589454) (lf 1532043) (lf 1532043)) (node (lf 59928820162573) (lf 8191291226307494019142) (lf 59928820162573) (lf 59928820162573)) (lf 16980582645) (lf 13691314252)) (node (node (lf 11879653541) (lf 124807857881120) (lf 11879653541) (lf 11879653541)) (lf 999917328870719638) (lf 17249050873) (lf 125353386082400))) (node (node (node (lf 1597587) (lf 119858847760436) (lf 1597587) (lf 1597587)) (node (lf 101167217918116) (lf 7674728318260832927758) (lf 101167217918116) (lf 101167217918116)) (lf 135805189808295) (lf 3391835)) (node (node (lf 5435957263) (lf 138552156323916) (lf 5435957263) (lf 5435957263)) (node (lf 1026930679425286276) (lf 7231952429390097743908) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114718415) (lf 11543814188)) (node (node (lf 1297089471455625232) (lf 1144034160576036954) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 122609573945543) (lf 7986667575) (lf 16643981319)) (node (node (lf 6862972516324592599178) (lf 1022424878693253158) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1558312547588464722) (lf 3260685) (lf 1116988375703683118))) (node (node (node (lf 1368199) (lf 981886979388424246) (lf 1368199) (lf 1368199)) (node (lf 136901614280857) (lf 140749836845076) (lf 136901614280857) (lf 136901614280857)) (lf 893027) (lf 3359083)) (node (node (lf 10182836929063844724740) (lf 17046683732) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8486466154191170060422) (lf 1153035864956862502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974965) (lf 981883683873701940)) (node (node (lf 99517413499043) (lf 124808529051660) (lf 99517413499043) (lf 99517413499043)) (lf 101553310987325458780586000) (lf 1024123) (lf 113258758144078)) (node (node (lf 34637904994319) (lf 1022431476971077688) (lf 34637904994319) (lf 34637904994319)) (lf 69825498701903) (lf 3326231) (lf 17046945918))) (node (node (node (lf 1384583) (lf 136347495596086) (lf 1384583) (lf 1384583)) (node (lf 68723570860077) (lf 1153022669743390742) (lf 68723570860077) (lf 68723570860077)) (lf 1859787) (lf 3219847)) (node (node (lf 2214797335) (lf 16912449632) (lf 2214797335) (lf 2214797335)) (node (lf 5302231115) (lf 999913472794427452) (lf 5302231115) (lf 5302231115)) (lf 2023603) (lf 119855693643830)) (node (node (lf 1035923583082487942) (lf 15234564116) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14430134419) (lf 14093884496544902529118) (lf 981902375571374166)) (node (node (lf 8781442908838841073806) (lf 140754334302278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1004422578034032798) (lf 3473719) (lf 136350985551916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351119769646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 140752387293196) (lf 12148170899) (lf 12148170899)) (lf 1099008066820260036) (lf 3457359)) (node (node (lf 9961448974183116652550) (lf 1135009369000935482) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 13624729795) (lf 999903577189629984) (lf 13624729795) (lf 13624729795)) (lf 7449927759) (lf 102265185689658)) (node (node (lf 981886983952547978) (lf 1135024762163740756) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 14027432133) (lf 1153043564356943952) (lf 14027432133) (lf 14027432133)) (lf 16980549813) (lf 1106004)) (node (node (lf 3154485291) (lf 138003608223776) (lf 3154485291) (lf 3154485291)) (lf 9076798001593970114710) (lf 3416479) (lf 139647037456480))) (node (node (node (lf 172037) (lf 138550545711156) (lf 172037) (lf 172037)) (node (lf 134152768102564) (lf 1153035863346249742) (lf 134152768102564) (lf 134152768102564)) (lf 1108012517094375590) (lf 3539291)) (node (node (lf 3288604689) (lf 119860592590926) (lf 3288604689) (lf 3288604689)) (node (lf 56630151028807) (lf 1153029267752779812) (lf 56630151028807) (lf 56630151028807)) (lf 17248936113) (lf 95666571755566)) (node (node (lf 11208532131) (lf 124807724097604) (lf 11208532131) (lf 11208532131)) (lf 113813078204559) (lf 17114783975) (lf 17046741118)) (node (node (lf 26941055082509) (lf 140752723427366) (lf 26941055082509) (lf 26941055082509)) (lf 14967070923) (lf 3211535) (lf 12483543098))) (node (node (node (lf 204807) (lf 688182) (lf 204807) (lf 204807)) (node (lf 1116994424494424216) (lf 140750776483860) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 909387) (lf 3285391)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (node (lf 598087) (lf 1153025970023153712) (lf 598087) (lf 598087)) (lf 974931) (lf 1116991671687872519)) (node (node (lf 125906229502117) (lf 124804099473422) (lf 125906229502117) (lf 125906229502117)) (lf 14027448525) (lf 2072827) (lf 1144027564110495822)) (node (node (lf 91277957943849737030778894) (lf 124808529051708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 69825364418639) (lf 3277089) (lf 1117010365936238678))) (node (node (node (lf 1384581) (lf 139646433230902) (lf 1384581) (lf 1384581)) (node (lf 34638576148527) (lf 1153025968278323222) (lf 34638576148527) (lf 34638576148527)) (lf 8389501029) (lf 3441021)) (node (node (lf 3825410069) (lf 138553766936676) (lf 3825410069) (lf 3825410069)) (node (lf 13758980291) (lf 1153029269497610302) (lf 13758980291) (lf 13758980291)) (lf 9224480056518695862450) (lf 136347495350279)) (node (node (lf 3288670247) (lf 1022431474689376278) (lf 3288670247) (lf 3288670247)) (lf 5704818709) (lf 115457101795695841518534718) (lf 1035945571099918422)) (node (node (lf 1450033) (lf 140751447810128) (lf 1450033) (lf 1450033)) (lf 6510338129) (lf 3391803) (lf 98967723868206)))) (node (node (node (node (lf 1138823) (lf 9298086850338686091310) (lf 1138823) (lf 1138823)) (node (lf 29140480991253) (lf 1153003977508569102) (lf 29140480991253) (lf 29140480991253)) (lf 9003074083391570215076) (lf 3342673)) (node (node (lf 113811198828687) (lf 113263388508236) (lf 113811198828687) (lf 113811198828687)) (node (lf 55531042054213) (lf 140751447654432) (lf 55531042054213) (lf 55531042054213)) (lf 7449731119) (lf 112160790339660)) (node (node (lf 12819095695) (lf 1135033558256894036) (lf 12819095695) (lf 12819095695)) (lf 52232238784583) (lf 8121147495) (lf 14630838362)) (node (node (lf 11611234467) (lf 1022413883442593828) (lf 11611234467) (lf 11611234467)) (lf 6510272537) (lf 3178761) (lf 1117018060974129252))) (node (node (node (lf 1613957) (lf 981883680853753908) (lf 1613957) (lf 1613957)) (node (lf 34638307581975) (lf 140747554865172) (lf 34638307581975) (lf 34638307581975)) (lf 57731273498665) (lf 3424613)) (node (node (lf 14027202705) (lf 139651802185806) (lf 14027202705) (lf 14027202705)) (node (lf 98531217821732469624815622) (lf 7010591501604692099110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906513073) (lf 927837189810274350)) (node (node (lf 12013854883) (lf 15233974284) (lf 12013854883) (lf 12013854883)) (lf 8781587041621250719886) (lf 8121032761) (lf 112159246516300)) (node (node (lf 1062946280693907620) (lf 124806381764656) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 2072781) (lf 3227925) (lf 1294420))) (node (node (node (lf 598033) (lf 15301640246) (lf 598033) (lf 598033)) (node (lf 94905178124558541550665770) (lf 140747554947094) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 109412288176133264657432618) (lf 3424627)) (node (node (lf 118208171548823) (lf 125358956118106) (lf 118208171548823) (lf 118208171548823)) (node (lf 7047028805) (lf 1153043562209460272) (lf 7047028805) (lf 7047028805)) (lf 2023669) (lf 1105974)) (node (node (lf 8412526040113556504708) (lf 140754333843470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027432081) (lf 2072701) (lf 125353251864660)) (node (node (lf 97318524477583) (lf 1130517868430622782) (lf 97318524477583) (lf 97318524477583)) (lf 140202699612367) (lf 3162407) (lf 102266124582956))) (node (node (node (lf 1384601) (lf 1135043453861691446) (lf 1384601) (lf 1384601)) (node (lf 105015911243935) (lf 8191291199919214952470) (lf 105015911243935) (lf 105015911243935)) (lf 8389500973) (lf 3359103)) (node (node (lf 466969) (lf 138555109113976) (lf 466969) (lf 466969)) (node (lf 14698537163) (lf 1153043563148984382) (lf 14698537163) (lf 14698537163)) (lf 8121131093) (lf 12483354682)) (node (node (lf 3825541157) (lf 124805575901216) (lf 3825541157) (lf 3825541157)) (lf 6376054807) (lf 140204310257855) (lf 1144031962157006934)) (node (node (lf 1369121227708629008) (lf 140747017928716) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 827491) (lf 3244349) (lf 95663954509870))))) (node (node (node (node (node (lf 286727) (lf 112161863598126) (lf 286727) (lf 286727)) (node (lf 11879686289) (lf 17180131340) (lf 11879686289) (lf 11879686289)) (lf 1859747) (lf 3260741)) (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (node (lf 139650796044462) (lf 140749299908640) (lf 139650796044462) (lf 139650796044462)) (lf 1941677) (lf 3506559)) (node (node (lf 1794207) (lf 1135020364117213262) (lf 1794207) (lf 1794207)) (node (lf 44535388921869) (lf 8191291225207982391364) (lf 44535388921869) (lf 44535388921869)) (lf 7852564565) (lf 981886982408585274)) (node (node (lf 11342766245) (lf 124807320944672) (lf 11342766245) (lf 11342766245)) (lf 135804653068439) (lf 141304359002361) (lf 1117012563415990362))) (node (node (node (lf 1335435) (lf 113261777895476) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 1153022669206519822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 108203214782563847118798886) (lf 3277145)) (node (node (lf 1140973581) (lf 125358016593996) (lf 1140973581) (lf 1140973581)) (node (lf 125907840311491) (lf 6789194542823244169252) (lf 125907840311491) (lf 125907840311491)) (lf 17114718439) (lf 125354929872996)) (node (node (lf 122608365592719) (lf 1144031961552781398) (lf 122608365592719) (lf 122608365592719)) (lf 100948774286038799349235726) (lf 8523800631) (lf 15436128358)) (node (node (lf 11745452171) (lf 140752723410980) (lf 11745452171) (lf 11745452171)) (lf 12691900407449786056728) (lf 3326217) (lf 1135043454599921784))) (node (node (node (lf 581639) (lf 1144013269855109172) (lf 581639) (lf 581639)) (node (lf 11511025036863824265240) (lf 140748494503956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 13282196222757367775272) (lf 3457383)) (node (node (lf 1237139) (lf 15435874388) (lf 1237139) (lf 1237139)) (node (lf 127008023109831) (lf 7674701309857208188966) (lf 127008023109831) (lf 127008023109831)) (lf 1153052362329948336) (lf 98964972421172)) (node (node (lf 88253503491431971867082756) (lf 15234203660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 53331750412365) (lf 136905708437688) (lf 113258758045774)) (node (node (lf 1433647) (lf 882806688678707256) (lf 1433647) (lf 1433647)) (lf 69825498701915) (lf 3211543) (lf 15436333158))) (node (node (node (lf 1106053) (lf 1117004865827602486) (lf 1106053) (lf 1106053)) (node (lf 1126004372998078634) (lf 8191147084731138834454) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1958115) (lf 3424633)) (node (node (lf 963857191877664902) (lf 15301640288) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 14027399367) (lf 999903577189630012) (lf 14027399367) (lf 14027399367)) (lf 2056439) (lf 9060384822)) (node (node (lf 783718705347707014) (lf 15234203668) (lf 783718705347707014) (lf 783718705347707014)) (lf 6107619411) (lf 14020088513050675347516) (lf 136348502523988)) (node (node (lf 105015105872015) (lf 140752723673156) (lf 105015105872015) (lf 105015105872015)) (lf 140202699579551) (lf 3309873) (lf 11543511084)))) (node (node (node (node (lf 548875) (lf 119858445107246) (lf 548875) (lf 548875)) (node (lf 3959873587) (lf 140750239547404) (lf 3959873587) (lf 3959873587)) (lf 107598678076773038304280612) (lf 3375437)) (node (node (lf 9887652990688889487364) (lf 136351925076026) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4765294659) (lf 122052099407904) (lf 4765294659) (lf 4765294659)) (lf 16980484269) (lf 125353386082309)) (node (node (lf 1794187) (lf 981897974907617358) (lf 1794187) (lf 1794187)) (node (lf 12249124497688531386436) (lf 1153035867104346182) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16712114405) (lf 13825515598)) (node (node (lf 12416524453) (lf 124808529051680) (lf 12416524453) (lf 12416524453)) (lf 1108007568553951382) (lf 141304291885304) (lf 126452897726560))) (node (node (node (lf 1597603) (lf 12080382004) (lf 1597603) (lf 1597603)) (node (lf 134152768102578) (lf 8191237152325639897102) (lf 134152768102578) (lf 134152768102578)) (lf 1108016365720846534) (lf 3440987)) (node (node (lf 2214731789) (lf 139651667968076) (lf 2214731789) (lf 2214731789)) (node (lf 1026932878448541828) (lf 1153022670682914852) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114718383) (lf 11543830572)) (node (node (lf 1297089471455625232) (lf 9298276025712291807322) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 114912858267791) (lf 17114800375) (lf 16644104312)) (node (node (lf 1417261) (lf 1022425978204897318) (lf 1417261) (lf 1417261)) (lf 1558312547588464714) (lf 3293453) (lf 12080889908))) (node (node (node (lf 1630343) (lf 102261024309302) (lf 1630343) (lf 1630343)) (node (lf 101716906541208) (lf 17180360724) (lf 101716906541208) (lf 101716906541208)) (lf 893003) (lf 3391851)) (node (node (lf 10182981044251920580612) (lf 119861129461846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8486466157489772093574) (lf 1153043561538371622) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 958563) (lf 1026919680013271092)) (node (node (lf 125905692565667) (lf 124809468690444) (lf 125905692565667) (lf 125905692565667)) (lf 12396576851988690042896) (lf 1040507) (lf 1035941173053407310)) (node (node (lf 25841409253391) (lf 124806918635576) (lf 25841409253391) (lf 25841409253391)) (lf 52232909938767) (lf 3178785) (lf 117658348077140))) (node (node (node (lf 1646727) (lf 138546787287094) (lf 1646727) (lf 1646727)) (node (lf 68723570810925) (lf 140747555176470) (lf 68723570810925) (lf 68723570810925)) (lf 1859755) (lf 3375485)) (node (node (lf 3825410071) (lf 17046683744) (lf 3825410071) (lf 3825410071)) (node (lf 6107537483) (lf 140751447654460) (lf 6107537483) (lf 6107537483)) (lf 2056371) (lf 125353251864630)) (node (node (lf 1035923583015338118) (lf 17181728788) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 981902380672499858) (lf 14093884496544902529086) (lf 117656804655190)) (node (node (lf 8781505959783715651726) (lf 1022439175163199568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1144036915530088606) (lf 3227961) (lf 138550008840236)))) (node (node (node (node (lf 1138821) (lf 138550143057966) (lf 1138821) (lf 1138821)) (node (lf 12550824099) (lf 999877188910219278) (lf 12550824099) (lf 12550824099)) (lf 1099008066820260004) (lf 3211601)) (node (node (lf 9961593089371192508422) (lf 9298140900131284402234) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 14161600707) (lf 140750239547424) (lf 14161600707) (lf 14161600707)) (lf 7449927727) (lf 1294469)) (node (node (lf 10671546511) (lf 125351037239380) (lf 10671546511) (lf 10671546511)) (node (lf 1062963875027697860) (lf 140751447851088) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16443547829) (lf 14362386518)) (node (node (lf 3959791659) (lf 15234564128) (lf 3959791659) (lf 3959791659)) (lf 6510272597) (lf 3482023) (lf 1035953267547095140))) (node (node (node (lf 303109) (lf 139650057355316) (lf 303109) (lf 303109)) (node (lf 34638441930791) (lf 1153043559927758862) (lf 34638441930791) (lf 34638441930791)) (lf 9076870067985174806694) (lf 3318163)) (node (node (lf 5436088337) (lf 13825212494) (lf 5436088337) (lf 5436088337)) (node (lf 56630687948871) (lf 1153030367264423972) (lf 56630687948871) (lf 56630687948871)) (lf 16040730801) (lf 837765197262700590)) (node (node (lf 11476967587) (lf 124804099325964) (lf 11476967587) (lf 11476967587)) (lf 131405532684431) (lf 17114783959) (lf 17046757502)) (node (node (lf 33538393350157) (lf 140754334040102) (lf 33538393350157) (lf 33538393350157)) (lf 1827035) (lf 3244303) (lf 1116994972773449786))) (node (node (node (lf 335879) (lf 14362001462) (lf 335879) (lf 335879)) (node (lf 136351858360472) (lf 999913472794427412) (lf 136351858360472) (lf 136351858360472)) (lf 909355) (lf 3482023)) (node (node (lf 10256632912558071889926) (lf 138552827412566) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7047028807) (lf 1153029268558086192) (lf 7047028807) (lf 7047028807)) (lf 974899) (lf 1144013269854748679)) (node (node (lf 6641602578041397330052) (lf 1022424877082640398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912858316945) (lf 2089211) (lf 117656804573268)) (node (node (lf 97318524510375) (lf 15234564156) (lf 97318524510375) (lf 97318524510375)) (lf 122610245099727) (lf 3195173) (lf 95669054717996))) (node (node (node (lf 1646725) (lf 1117018059967332406) (lf 1646725) (lf 1646725)) (node (lf 69823216705591) (lf 8191237156723686408214) (lf 69823216705591) (lf 69823216705591)) (lf 7315693645) (lf 3473789)) (node (node (lf 204821) (lf 139653278580836) (lf 204821) (lf 204821)) (node (lf 14698520779) (lf 1153030369009254462) (lf 14698520779) (lf 14698520779)) (lf 2007157) (lf 136348502523958)) (node (node (lf 3825541159) (lf 1022439171270885398) (lf 3825541159) (lf 3825541159)) (lf 12544308434414017740820) (lf 141304358953183) (lf 1117010363385823239)) (node (node (lf 11215841098488869093392) (lf 140752723771472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510338081) (lf 3440955) (lf 11677384750)))) (node (node (node (node (lf 1204359) (lf 1144009971320225838) (lf 1204359) (lf 1204359)) (node (lf 33538930286629) (lf 140747018076174) (lf 33538930286629) (lf 33538930286629)) (lf 1892455) (lf 3424597)) (node (node (lf 6420178585566483398790) (lf 13690896460) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 55531042086981) (lf 140752387293216) (lf 55531042086981) (lf 55531042086981)) (lf 1958119) (lf 113260301967438)) (node (node (lf 14966579343) (lf 1135043453861691476) (lf 14966579343) (lf 14966579343)) (lf 44535523106831) (lf 8121147479) (lf 1106016)) (node (node (lf 12550774955) (lf 1022418281489170468) (lf 12550774955) (lf 12550774955)) (lf 8120967253) (lf 3211529) (lf 1135032459483644004))) (node (node (node (lf 1105927) (lf 98962489638964) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855654) (lf 122052099178516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66527500755017) (lf 3457381)) (node (node (lf 1204243) (lf 14362001492) (lf 1204243) (lf 1204243)) (node (lf 118211393167559) (lf 7231952430489609371686) (lf 118211393167559) (lf 118211393167559)) (lf 17248690353) (lf 963865986829303854)) (node (node (lf 12013887651) (lf 124805575901196) (lf 12013887651) (lf 12013887651)) (lf 8781650092566125297806) (lf 13872496543863466164280) (lf 1026932871938015239)) (node (node (lf 1062946280693907620) (lf 140749300326448) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16913219788) (lf 3277077) (lf 14362591318))) (node (node (node (lf 335897) (lf 15435874358) (lf 335897) (lf 335897)) (node (lf 11585104751533025091626) (lf 8191093041535610290198) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1958125) (lf 3473779)) (node (node (lf 118208171532435) (lf 126458467762266) (lf 118208171532435) (lf 118208171532435)) (node (lf 663625) (lf 140749836877880) (lf 663625) (lf 663625)) (lf 2056437) (lf 112159112134710)) (node (node (lf 56628540153895) (lf 15233974292) (lf 56628540153895) (lf 56628540153895)) (lf 941365585509941392) (lf 1711436586065756268) (lf 125351037140999)) (node (node (lf 105015240155279) (lf 140750239850558) (lf 105015240155279) (lf 105015240155279)) (lf 122610245034143) (lf 3408175) (lf 112161729380396))) (node (node (node (lf 1646745) (lf 112162668904506) (lf 1646745) (lf 1646745)) (node (lf 140200551866543) (lf 1153035863883120662) (lf 140200551866543) (lf 140200551866543)) (lf 7315497005) (lf 3383707)) (node (node (lf 12416393367) (lf 139654620758136) (lf 12416393367) (lf 12416393367)) (node (lf 13893197963) (lf 140750239891518) (lf 13893197963) (lf 13893197963)) (lf 8121131061) (lf 927843783054671879)) (node (node (lf 7046766629) (lf 124805710135328) (lf 7046766629) (lf 7046766629)) (lf 5839052823) (lf 9445881521099734106334) (lf 119855827910746)) (node (node (lf 11879702701) (lf 90162369560588) (lf 11879702701) (lf 11879702701)) (lf 843875) (lf 3309885) (lf 1135002771930923054))))))
set_option maxRecDepth 524288 in
private def p17584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bec0cb826d0be618b439a85670cf918b629785808be7083c0df86ad04da065c01e84150e42140423a854d04e617ca2f6c017037e1cc401e841500761c84356826f085305145584067820a1a5a00bc03b002e1384279806704661b22121c2f1163d019e00b84030e4e1ae4033807516fa01cc01d821b0db6093c0b089a912c6088c4cd40178e6200f420a8067003200ec03a8bb7002e10a42b58a490e421ae437d86c907fa126c13c81670db60a1c5ec8527041e1c9c0b08ac51546102c21386470cae17b411f824304590c8e01d83228853153401e841500ce006403a816717b2292439086b90e6a1bec36d872707fa11d42978ba10b02066424b852b02c20f041428bcd07d20f8438b870f0e360adc178862d168a10a2524c03b0d920c8e2888b34802f00f420a8067003201d40b38bd9002e0c8c2b58073043601d412780670032059c01d82870d721bec36d872704f20584524432386461c82524cabd1492088c55143238db61ae4393816100ce01d400c816700762f4435681451549005e03380750032059c5ec8731007a10545db80170e6a15342978ba10b0209cc14283e90e421ae437d86db0e4e1c3c23a826b0332006c24b852b02c20c8a2b1c54d0ac5006e0cc8b28802f01d40388bb717a2082439a852f174212842c084c7002e006c1db826508e60cac189830097b314c45e74bd7893e130a5b0c36707a20eb226bc56116c2135a30ac6570c292f561e8856c8be709742b3c5670be52f4e2a9819904ea09725e8c03b168106fe01d81ff033606fa561c1731365244e032891301252afe0388075041116062508580954300ec01e8aa11586102c55f4bcf893e10c25e6c3e717411056200850f082918fe32b863e8b67010433585b3012d2f2e24984248b43198c2d0806497930d445dccbb900c918f631e86690ce92f1e07f808293f704bc4fd83a6924f18842e2c66b0b8919ce5b286308cb719cc32d84da924b24943ee826b0fb12496136826f1045248e3eb826d1001168e2d180648b7719b42dd491393da167a487c5d30261243606080d89217242c1e183c5078e2432485c90b12260f3c493490b87a20f4c48543d5921e0f544914911924a0f24488490987960f344844b5987a223422d4cb590b511ffe3ff8900978b26dc48045eb8cd217aa5e1c5090cbb19a432e84da8c4b198c3124bc18b9e2efe33585b2977b04b44fdc6250cc6174a4dbc9b7112127b633685a8936f09dc43147ff84ee09e43ff478393f626dc21089ec8f031e0c3c080828b47168c06786550b7d2ee65dc85a0977718945dcc6630c312ede27384df0a81097e0cb826d04bd2ed60ff84a503dd180e58f8503089e157a2fdc5fb0c0618d25d9c5570a6a129c2c04bb18aa609dc5c84baf8c0617ea5b2c6570c8d19f62a9827716c915be163842e89af19f42f9854f0ade135c12e4bad967619ba5d5c36707860eaa5d4c55b0ad213941334b6787fe2d9a5d3c523092615b25bdc2b708492dc62cd8b708c9f0d5419e462d8c5a193c5bd4ba5868a13025d1c5d516bf2d7c03245ef8cc617ba328c48509811176328845c974312842bf46718a6e15fa2cac5950ce12da62a882ef08f62da25cfc1a508e52e761798b9b813a0cfa5ccc49103812e5e0cf81c08c5719fc3154b718aa20ebc1d6845516e115ce2a78572972b12642b94b938942160a5c8c5270ae1166e2a6867d0d02166c2ca866f0c5a0ebc1d6844f09a2157a5c7c0c701d12e362ad82810b090e4e04c8208871b0e4c275838c9717126c2a7852704f615ba5c4c2ff05f600c25c3c54f0abe165c5c2c54f0a46124c2b74b8387fe10a25b5c2f316d52e062c4858096ff061c20b4b7d8806101c0b44b7b8756136422e464d8b36193422e463388ba19bc33f864c8b3316643194b7988f62dde1e9854f16ea157c337859b0c5619f45984b7587a60bc424c854f099a13442b68b3907550be6339862c85eb0be417a803096e715b459ccb390c591916322868296e313542b64b6f880a101c0184b6d8a4a0f542b646118cae18425b5c49116912da634085950c5a19f42cd866f0abe13441d546438a9e15ba2fac4010a26122420b45df880212345a4459796c219f2191c3ff0bea17e42ca85970bbe190c32881d508520c8c22e46458cd21912129c25308b92d9e15b842896cb083c12e456d8a9e15b2307c62b0cfe183a5b1c62b16c319fc33745e18cae17825afc6550b452d7614882ca846b00ec0c3813502b508b611684e504692d6e2dd8b598cda17425abc0af02552d56108826696a7100c215847296a304d40ac4b4f809e0a5417982c8969b2d24239855902292d2e0c4818703790cce199829505912d262ad819f08e52d1e17b8472947f29042bd8a3e968b19cc32145d78cda175a5a1c187009a04d40b546098cd618222b3c59b0cde159a5a0c19f03852cfe2aa84890a2615a2329c61308ba16643294b3d89620d0a59dc67f0be52ce62ca8680966f0b0c0184b2787fa142423c8b26966b08441194b33880210522e4c5c90cc616da598c54f09320bc42b684d507552cbe282847d04de1582596c681165719cc2fa4b29841a0972593c14508212c962a7862b0c5a166c2ca866f0d02157c225856c9647117434082538ce6193a128c25300fa0942590c20f04c12c7e2a8836507552c7614882e50a1e0ab258dc67f0cf9) (ReplayFast.packedGroup 6 0x190c63ccb2d04b92cde1b68c6d0716037c59b4c77831a056a63ac18f02b12f2616f83f9016e2f22492c925106a1fbc134889098e70da41c74c718896190a522c035007200dc5224c6f85be27ca636c36d071d31ae2918b850c8a198a634c07904ad2c861728b2098cf04cc0a34c6592da08944d24c638a022e1a630c2f3062d317e2938c3298bb11f42b24c5b8b76171a62cc1a516a9315e27c856297d7140c5f5441188ee10422d6c5ad0b7d315628d857098a714342a04c518a4a15c2627c47b0ac9313626a84550755312e34386790ae615c42258c49899a157a2b7c4a90a7215ba623c1450a12103a622c26b0035310e24d8572988314542b44c3f8a3a197261ec19b038130ee0cd8472987302bc0494c37895e09fc2c24411853e10425a2c211168a2d5261acb8908e530ce2af85970ae1302e2548c0a9863145c5994c2f88b20eaa5f6c47d0abd2dc623d8bec964b2c945b84c2d82aa105a0e9c16103a530ae1ff852b0cb92cc624e8b30985314142b14c278b4a19ba5d1cba3025530960b08ac8984713e45ef4c2188e2070260fc2f307d930760c5816c983708441174c198a062f7c5b1890c982f067c1334c15842213d25dccbb9069d304e23a85010abd30460cf8b54981f05340de4c0d86ca2dfa605c2c7067115fe29a84a70afd302659283ab089e11542af85970ad9301e285865c96ff140c3018b2507561a045bf4c0396360eac5bfc4550ad90eb62cc83ac886b10bc21a845f09562dfc6018166980b165c2b04c03826a105a600c29105912a6e54e8a9b063e287a5ffc37514b52ff617c83aa97f71504288824e97f3140c5ef44db8b32136a5f3c48917cd027e044809e97ef031c5fac0ff01c107c627d84390a7d07be0f781f1034605aa5f9c1790b412fc60d28266814b022405241fb8b3e179c0fd4bef88722d8623b8b6097db2d8c2b04beb88fa15825f4c18502ee109a301c2f90b2a180a5f3c51316652f9604480a097c714bc2bf4be185de1962586c34716192f7e23d855e97bb13e45edc47b17962f665b1855e979b12b43384bcb86ce2eae17783aa97230bc41d54b818b3e179c0fe4b7b88f62e1a5b0c29f08192cc60ca845c867711a419d4b2185220b32489c599075524361778b1e8cff00cc489466d80922f62301c54d0c0519ae2948b7a8cd30f4c598442787fe109a00dc5530035199e021890c8cc70ffc5e546618aae2f3232fc54f16c1097e2a9825e8cb315445d546578922070a32ac5571701192e2a78b90881b0ff420640cd806a0332212c3ff0849052601b8148828f00dc0a342a180720a82151c0390545023e019808e812300cc04840938066024a06cc04301b1035e02180d681a300d406840958082025204bc041012d034e01a80d2854b00e41524163808a058a067c035019d19262a98b208577011c15d42bd808e0af215cc047057115c62a785708b4b19fc2d246078caa181a2ecc6550bb116b632a85ac8bcb19542f245b98caa16e230dc6550c35182e32a860a802b198c00a46398cc61922302c6630c0916f633185bc8c2718e4309445d8cae1172314c6690ccd17a633485e88c3f19a430f46018c0218a230ec6010c391836300860c8c6f18dc32545ff8c6e17fa2f3c6370bcd176e31b85da8b2319b42c845dd8cd6177226dc66109b5169e32f84da8b4b196426d40658b4e01922cfc5a500c916762cf80648b27167403240158b2600522c8c59100292e562a78b9484bb154c12e42638aa6098a130c55304c1157e2a6855e8acb15342b245758a9e15d21d7c551075d0eae2a883aa875b15441d643b18aa20ec2207c3fd081d10461fe84108653013c194462d8aae18b22c0c5570b012f3e2018bce94af0d5452b4a49890a29225cbc491172d2ed60cd8bb49727155c5c94ba18aae2e82338c5570ce12dfe2008b7e96bb013c5ae4b8f80962e3a5b6c49916d92d562ad8b548667013c1994b51830e2d420b3c04d02cd05a6026816882d701340b5416f809a05ba166c04f05990b2e02782ca8593013c16442cf809e0b3a2c1c5570b0515fe2ab857e8b0b155c2c2416d809a05b20acc03b02b1050620381408533101414c40a38092028a052c049014910de201843681c7012c07140e580960392074c04b01d1039e02580e6813f012404f40a180920282070c04b01c1105e20084168837100420d4435880610d2219c403086510c62018430885f100c21741578076055a0adc03b02b5057601d815c855700f415542a9807a0aa2157c03d055d0ab601e82ac856300f415842678ab6099a597c54d165d10662008418883b100420e45698aaa15a255ec54d1579294e01d8a52882b120420a41bf890e06fa5bec04d16f92c7601e8b1c97b3027c0458bd1811a11ca14bc2cd080a0a5c27a4b4588de06ac0d484f506db0dac1b6803096532a441fc8aee884f124c213432986520a541654ac589c213a42a04abd8aa2154c44b4aa58a66128c2b7c4030add2a8e027838c8a97143c2a045498a9213742a54a5789460bcc19f4a5380da00840ad4a1794ae285c18f8a529493128c1aa84c686b3128c1ac84c08acf15342b3470f87fe125c295870e8c8f066413c86468e1f058421346478936135e2a684d68be7140423a85618a9a15822f6c40317b1005e398854d007a10545db8017037e17b439086c90d5a11d428086db0646)) (q (ReplayFast.packedGroup 6 0x1640ad4ac39586033265ec29105ca0aa2640c0b30616024263fc53707c625ea5e6c085014e025a5adc0cf158716ec2e8812a8c5b162c3164a2781821e424eac04718fd16b64f685ac938b0c8404b49ab83a202524c9c187197d168e01a85a2813f047404f497b895a16124b2c4f90ac125761f18bcc92b72cfc1df41e3866a0cdc23941db83b6078c2394905805e056a2e0c0eb0b8100063058b5f00020ae23c8c12d16b6033a396c2e9190117fe1bf897a8bfb02245b745af98ca275a138c46f04e111163e687b504ee1ec2221c88904ee216a21eca27133e27141128964854316342b44271838630b40e04013891e13842b4858d0026265c0098401077a1014157895f088a1cb206bc0eb0182035a009c48f09c20ef423785690aba17f40e1818d185a086c2008405055e264c2018407035e12fc0ff89f702d2004c4a889e513e602bc18582a080271e444ad80b704e2004c4d6895d12d1004e05b82710616004a138c939128203cc1384013816e004c49c82a1812617fc2d74013880603cc009894104e301140bc82708027024c2d585bd0c0a033400280130cfe0a84221843d1209264e2018401080a0abc20381af13ae259c4e9894705ba03cc05784bf03fe27540b4830b132626aa4fbc9f713ca0b644f9499b93362b0c4d24c67844a319a2fec48f08de0702138c5a10bfa09c22ffc5ff04e12d2e5a5816a991f14f41244c878076070a616c401080e31da513ca2712ce087c4b04a278442088c4d049fb846609424cdc17f02f2266a4fbc2e105ba278a4f7c0af016e25324c9c045190d256e3c8896b13c625344d880f305ba02bc4ad495d81e6256e02281790f3716842ce85ab0b5b16ec2d64791806a00e44b4477787f227ca3b8c76513260fd44c7476587f20fdc4f7475f87f225aa2e5c5cb01b11cb620084031192231421c88c68dab20a4418829f104908ae2008407045518e6205898a8c0f02d45c045dd81320cfa2e1c403080e05aa2c9c37513cd11161ba898a8827100420282ac87ab18dc2cf41f9839607e21c4c9f707f226621c1c31505d20aaa199c5dd0b2508ae0c7815a831715ac48583d4827b16245d0412f821e042c01840d18a2e30b202bc04300ae287202cc48d1665015e02b8047146608ac50c805914622c7414882a30a2e04f451c40599432011c519812f070a28dc1bc804514460dd402c83330316102411a8a21081628e202cc375146e0de4002805500b2086c06885c30c020e8c199c3f7143d0a8e14882ac8457011c519812f070a28dc1bc804514460b0417382e5168628e451a8a3114420fd4205818b06ea28620c5c00900aa01641d182a30c0e189a097c057008a288c0238a331472062c03f808105ca0394518802b02d6286409783750eca14f412b8a26831728e40c580e501fe289c2a4853d0eca1ddc1cb87908317015c0238a33005a0b3450c812f027a145c1568a3106ea1d943af853d0816289c1158a20827b015c0228a23191e289c29e87650daa0dd41118a311442104c156412f808e28cc0228a23085613742888b1d0a1e32f45188a2106ea102c3af4057943e01145118047146625744ad805707060e2427a813d025e05ac0c58a390a82289c29e872c825f011c519837906660114511800500a601546418a39088a14f45138c8f0436286409785d10b760332222c05300aa01644fd4057808a288c0238a330ee2107c2168c831472256c4ae80c90666011451180471466014c02a805900ae1e6c513853d0eca039403f8a19025e0dd42e98a310c720a44222840905591e6e07f8c8f01ca085406584f48ee30114511804714662c845188cc31686288420d8a3908161d7c3b883990f35330e66180ff0a91330e072802b0a9233060c5816a990710b42a04333808a288c0238a3312ba256c1fc83f7146a28dc173832d19060e1419982cf005a00bc21580e500fa01e40b3835f090a130c0eb8c96997f04d40ab4cbd846a10c2133c2170352099a65dc48b054e107265cc0bd062d325e25e84b708e52dfe1b283d316fd302e17983551815199664b86648ce316243384cb782420fc265ac48318812dc629283671811132e5b88bca8993132c22f84c88cd70ffc3354b638abe2d8c5c84cb3895a0fa45c64cb186d20e2a657c2c70a720e2a5eac52517a9243e2d0890e97ff2ffc5854cad96362e9a655cbaf0d12190a654c5890ad1329e321845704b90dc62f4865d06e2089a5d2cba5061d329624f84c08ce312843384ca38c7e18c2650c5990cf2159264fc19704b9327658d8642993708541174c99838a07040a681a10061325e58d856c992b14141358560985b12346164b458ab62d12649c5030abd036e015802501b631b2064c0cb019213d261dc2f3096230ea646cc8d0b25324622f8469062d323e07f818b04a932362e280d6991702bc01980430182168a2e6c51708390d0630685cc86770cec1a04c89808e010c53c45e7894e16120fcc59f0bce07e25fdc08100fe2fec12b4c8782f219fa2c1c4af0506160a61dc491187531fe16b85a08bb7030406745c1818231fa031c18702cd0186030805d00c6051c2ed85c10b5e16b6066800b011d0036030805d001a00442d64c858b56023a2d6c08f0b5a033a641c32d070a0b22640c315055131fe33385c70b76033a63ec00b012116d64f685b498b7033462d80d898f7) (ReplayFast.packedGroup 6 0xcf26abc3cb12292d6624c8b589a93157c3378b1b167635243214c35894630d2689c47b1a25354e1fe84771aa535561368cfa9aa7154c24d819908b930be1078553078e0d946174d51879a2e5263dc39f1939098e131845708b631ea68dc49f1a3535062478c4083d7066c25281ff03d507b625281ec99f7148427c867c980b0f1c5d5481d873e129a219c49b086519f610782771862158433e8c048867126440e442f893e10ca160c539093e0b042174c9d894e216a4efc19f0411194625183550ca1129e67d8d4113be2cfc47383fd094e222410785530a4213f41de88a5193a236c1b2865d0b4a18bc31d890d17de0f042bf88e89a83277c2c484a6993b0eec4efc8ed1112083c4ef82731a7e1f9c25385530a4213f43e182831022041c46d8365184e006c47380d1105d129e44489df050e32742538d40993b277c29d88ed0b1e3272602cc311809353e1b2844c993b083c1398d3f19d61f9a33ec66f08ae2cec33e4c718332114a2cbc5971825114e2b3825c889b31c42268453193a157a613c3fd184e304a679c4dd19e5346e2408d1a9957065c655423f82c217dc2f5823e9a37346c2194d4d8906144c5994d4b86d20f5c657464d83321932685c3d91a1534fe0cb826d1a862eb412e49df93be33ee08287c296b30bb467d49df93be222469f84a786ca216c4778277041e148427e84a711d2352c1e988b70ade2d626a5c20f0aa630be5d886830cba114c6174bef89fa2fba4efc9df11b5352622b826293bf0eec3e1810511da34fc477853b0b1e216c29084fd1112083c13b89df1a92236c1b28c709a93041c3e14c718a9a196c32e86810cea31c269fcd490a6e34fc1f387c2985f15442b68683185e1a026a0c3bb11b5193624e82ed0c992fae1368d4117d534461788d1088d711ac0e04c7198e2157a6a4c39911a1351e24381c0988f10e46234d4589262e0a6a1c26d17d5006e135801a89eb14dc27a4d41975a097a69fc4a10b09337601d823292f70f744bd4b2389262c8a599c49f16652dce5b9890c966733745994ba588ee0a7c17784a1090604f41e0890d0c6218445d24d3d8b32243269dc3d3048530be32e82f9185d34e62518355098934de04e8a569977126c3214c9d993a19ba253cb85094e1a0200dccbb00352e7e2528b9e9a6b2ba41ba8a4e99cb12946724d33871e0e341b582ca9a6306241044d2f87ce0dba696c1410ce92e7625083e906aa2e72666c35518c12e660ff819b173105360cf8ccd0cae053417a4d2b85d20ac2481c47b12052fc614183e912f509fe13f8bf08ca7194c6624d218a6e12bc6904d2987ce1612690c3e71a41107601e803b0839349e29b838a9a4b0f141214d23895e348614185849a3f0ffc24a82f108b930fe1ff8c3e9a3b04141454d1b997a2cca639c53318e5346617085a09a2f14c42174d1589ca13b42a34d1385da1172688c49d08b9343e026804f086d34360408168826b04d40b44d0b8a6e32c25e0cbc10259342601a803906ed341e13985e699ff0ffc67f4d0585fa2e6a2d4c49f0b51340e1ff849508b934061b484f4894f13f42534cff8a521972253c3ff0a3a33ba08ac21302290dc625385350861050627e8370822b06740a0402d805a04525a3c485168d33f603e8079041133ee23f845c99f30644104429385260c02634c07b18d10ec61b282ef076133de0c8825699e314c4218448b966633c4154427d84fa316220bc41708360b94148848b05510b1602782c5006133d60258049025133ce4c9841699e302040ab841699df15441b2865a97fb095c1184b9b89622e6a5eacbd506ce0f445fe868099db121c2634c0f833a303a071c0ff01c533ae25281ff19d3121c261486d8a36149c436440f88ea14042074cd7809e335a0a0c14d02811956241865509ba15a2673c4390e1d33960cd848708e531de248865718ee07025d4c48f033e2ea2602cc050c85327e64a8bad188909a61068269193d2cde1f28b369647153c5914a2781da289a000c04700011e460798790979303ec5e44297809e0a5a655c5271955036e03980da991703b46454ce1841e338266bc4a719ad336e07a8cda938b02b44e24c6782e6319a067c0f3019d07c628e81f084e31184138466b892a19aa671c48119492fa62918be8884f148c213466781d6199a331c5230cc5198629b86608cab128432a40578082015a151c2e50545179e29a85e698030b94600432985ce0ca25aec2e516b92d4601d8b50995709dc655867c99c3065c13b825c99af14d42174b2387fe2c8c5c24215842a335a17ac10905e9337e2c48b3e987b07fc61e4cbb975e19ec2b14ba18a5e2e820aac51702aa195c65d81a1033a00c410a823299bb32f421743af87a60eba63dc3af167215d2618c44b08a231ea5f2c157186205625e8c50f082d069e0d381e917a10cc605d8331023e2f922d4c487098901862d48b56801b00340304cdb8446034a2d9c5cf001616ca66cc5330729335e109803080c704d40314cd581760d7a669c4a305e612142394cd188f60bbc1874ccf8a6e16025d0c58b174130562ad8c14999b2d24665c10d02122dba664c48505e6295c663c1db017219b2662c2ed061d1a2617382ca8bb71a242b9441981d6176a1a0c4810831071604280a7012106ee0dd846503890af61a082bc998704c42d685d0997f1204599405982ae))) (q (q (ReplayFast.packedGroup 6 0xd5e1ab85dc881b042c64d8c7516690cce48589108567042c03a803b00e62ff202ac435082e10c200ac5bd002a0154066427d85e62cf2085c5150215097e14e84410819042e61588830666145c288810b182619dc3de84750a9a09f41fe82b30a3a147c12f42b38a22230c1cd83330a2e1444609867716ca1ef413e84e30c9a10e41598ce7117e348440542b390d634841f387f91a4e0acc212464d8666145c0858c130cee1ef423a854d04fa0ff412fc8bf118e34842b7880b196622c2085cc2b11061444199810b0a2e11d41fe825f116223041dc889f18461934337425f8f7a09f426e880b1a222302085c8c3187a2304199851704fa13744bd827304be1f8c17e827d0216043c2888107095a13842438b4d033a1c4c38a812f16c20e6c45f4c3d9856220a5d6c45d1ac9097e136825f175a17ca615c1050f79300e13687f0884b125c2124897890e30f2326c5530c9904de09b81ac84fb144413e8d448cc710e4331427d8a2a09f22cbc2790b2d21ce44b826310e5203613c880c8b2f09ec425427d866609f440585170b2e2e2c42a427d8a2209f4131885484fb220c13e87bc881f05f42074beb8c56300a323cd2516722f6228acc7b0a210ce616183388667145446541638666058a288cd6f0c8e35ac28b8d6d18562fac2f9866f163611d428884f704fa35c46918b7716e20f1c5d38bb11ad222e4288856f10f135a628888d49a47144408388e08c8f35bc6b5851718562fac23a851109ee342c32388149a1704144474beb9ad635b4615851708ea14446918d69192619bc58d8beb102a223c24d82790ae62e141e683cb11f2342c45c4beb9a4614444478d6b17d6144428a826d0b1e33ac3f64d23820a35ba615c51117d623fa33ec26d0cf9116e13c85728363116c0d8433588e20cd40f94beb9af2145c6b584750a9a0ff428884dd17d630ac46487c907c2348c40a8c93093a066433b8d13077222aa615cc2b1ae92fae615851111c235e42508d6b0a22138c27084df09ba23ac397872b119222e44bd83dd05fa09cc5f587ed090e11cc0ce812f072e23541618d269af335c42888c2b022223826bbc39711a935c6288888e9a230f846914c2b985614446b5851708ea13dc4648cc511d532ce0cc8d109857144446483651ae214446b5854d0a2e13dc26e8c130cea35bc6598861111e083c6138c2b0a5a23e4685c56f11a9334660986770c220a7c60c83f519a12d861618d0a87ab0f4c5ca431185de0d9423b829f0a9e0ff45d5890d0c6218bc31f861108ba187c5b08311061e124c1bb817f05c202cc07b83d492570e5c4954d758a2223826b9c52710c130be2938c2e9ae3144445c4d6f8a221f226b6c51111d535ae288851511f935a628888c89acf15341fe8d111acb19dc6094d6386ca11d45b14cc586ca0f145b14ac381e62b0a28bc5110a2e33144794d618a4e19f2662cc7b0a2e2312651c047008a33125ecc49907a615b20d8c1b10621111e297854a87ab0f542234bab921a328c20844d588f613542668bd91755312e5b48c4b0ae2166426a8c049abf146c2b64d5b878e303232dc20b0a16196a5b9c3c716e5355e1e38d558ae6180c3404d5386720cf404e83ee83af062409d81d702cd352e04280949a93292c1ba8ad695332a641ba8a4089b715445f0836709b5347668e8c169a8b23341cf88ee879f0d9c1e78b909a0b03042d14cfb85de11724c9c5f5132610c2666c26b106d311e23c8c46973f156c5cf4b478ab22d1a5b8c3c716e1036e03580da8823141c2084cc58a463512657c48519992d862838b6087bf0f7c68246558b121952646c0451919316e24284c297a731ec13188cc907b11dc41e423f841e08fc40e413d89ba04f259ec3550671105e0318416883b122420e491d80ea00ec0398257045920f614f883c923719dc308883c920f027459e465385da194a41ec347198920e63158d24903b083c5e944a78182316a1b0c19904b9098e41e826317622074253836104ee2e1441c483d84c62ec41b082770a42190c24c84fe903b0d84131881d176120e61e383cb11be15bc467481d91860f1c46044ff916a0f1c45b4361877635741b084fd04ee148413186430896083c6a4436186c220e413b852104c6190c225820f103a13e427f481d84c62ec413b85210c8612645c2881c9073098c5d888391aaa1f9c1e387e4907323b41e388e2903b247448d89071a96355a1b0c27704c60d8429086430896083c27fcd4911950d8627c84fb09fe356c47a4263903a33ec1de82630d020be434285530776230441c87e3113e0d8426c8367032e11fc1778b590f7a22fc22e88b107ca124c65788c69073230444f8c051185098e40e826319f6123c06883bd07761a14460889f118a0bbc6a98c3d1015098e67d868105f2098c26884fd09fe0ef441c83bb107a301441f42639abe14841318c2f094d098e3408b2b04ee148410788c3078e098a6afcd5f11820e7c46d4d5f877633ee340859504ee14841078d5d09f2355467d87e31a9e2f7c3f283b90fbd33ee6ae84f9041e148413b86810b2a33ec0688d5f1a9e304c4624d5f81a21a042ca8d5f182623726afc3b901a213e4340859517be304c4534cfb9aba33ec13584f90d02165413b8521041e20a46a78bdf105a0ee4412429185220aaa48ac39b1229357663d88ca9ab7034441a4d598946) (ReplayFast.packedGroup 6 0xfe4475417788de10042308403080e05c40bb818502fe05e44cf89a9169605620bbc1710806101c4e7817702d626ca0bec1c9011203ec008838318de05f404480af0066004420082a3048e27aa0bec011070608d40e48089015e00cc07d8c6f02fa272c123c047121d08d60e484e909c2151c29e88ea8393022400883830eee1d7c3b280af006613a4270854701f631bc01e84f108060fe44e6853d030a0edc0fd89e9008e27542ce80650b5616ec3008235072e0724209895900de02042fe85c3072227cc494423588ce11b420c83a512ea0de4025811b0bfa0cf41f641fb82fa00420fcc2df069a2eec1d140b5816a02bc4a141f7808e01144d7418b9526230a0c0c9190872245a069c8eb193a20fa05fc5ff13d50226008818112aa0e0c044409f880210141574089932e263c170895f127a02cc61e80f701a625f44cb817f006e00f408e897f017201242038405011217f40188971017e323411e809f130d034e4cb80d3130606141c1898f05c2100420280fd187a2d3449e81af055e0a8c0598303131a011c33f40d3932e0e0c4c78401080e063c11581590436257c07b8035035e0b842378461127a070405985ad1a4e034c4bf41818022062c0c041df81d6129a0c5c40306322d744c6831f03150606008818102fa26320e5c10116dd06060088181031507262008405055e0c0c0e2894c832303ac682418b8706263a0c0c01105a602b42008405055e0c0c49e8085012216c430e834e82fb1004151414984761baa0a3c90903150046008896881eb13a427880c58096013c1c840c38b8a3302052c3a318f60e9a008c011014a27240c0817d137634444d14011929200444b980c10186278c05289c901ea119c23080b3018a033411189a31a221312062c043014a272407a80351a0216fa008c0c313c602944e480f5006a0b7c06285bf1abe05244ab80410b3a175c0c889a3044603340088147129206e44e941918186278c6af82df014a05244ab84f309c208bc0528d11137601044e480f5006a1004203823502ba26b40d781f88293012c0a489a3007617f20a4c0c50b7e05244dd80c313c6357c16f80a5139203d401a8223019a0014008859d0bae25240da81468293012c05289c901ea34444d18223019a02fc0c885fc818b030c6a580c4823b0624069c1dd16f9031601a80c313c60b7c05289c901ea2d7c02289ad014a272420080c5046a268c11186ca818b13cc20184e1168608c2061c98b018602bc4a440c3814a272407a812b014a272449a83fb0ba617542f280c31346034c10d80c481a702944e48d111376060407a80350802100c203840502ba08d40ad89e5035e26b404089d503ee27840e582cb065e255a062c0a513920fec49a80c3134634444dd81810ba617bc2e885bb01ea00d406680d3049200141d085a08187174c2f785d10bae16ec07a803502fa088c66d80cd0492091c0028011018a030c29084fd0b42051c0a485a508f218ec12f40a5814a262c079803513ca26ec0c180b5023a11bc2008461080625240e082e308761faa0bac319057102960ba80a4832301cc08b80e0813f077c04f4175897e279a08ec045194e26b2052c1911376329c4d68035008a352c0ba898b01e6278c4fb81c913b607ec0e58957038e04740528319179107ee4fb81fa839305d402281c903f50b8e2008407035e06d463a89a28323262c0c88957129202141718ca7135a352c02289f713c627b401a80f31702268c0e281730b42174c2db8097068e04b20c8c035194e26b46a58191134605cc4fb8045131603cc2d085d316ae25220c8c04903220b8c2008407007608ac0ac821b035e25242d680eb0bfa25ca171cca705c5352e6af89e29a47029c6a542e3935a348c4dd8175008a00d44f282e301ee167405a898a9a47279c4d68045006a348c4f2817901ee16746af84bf13c5357e05b898a9a4f01140bc859c9a470b8c4f24d1189e613841178c2c9a0327dc5af4b81969a06bc0474b6f82062dba21dc7e908762e0267fc049009a07ca673c20f08a7065c22940958152025466ecbbf1983173c095492198f62482656c07f0102095a127c07f0102093a4f9c9f313d131be1718c6e87071004202838293e727cc21089b0994f100c2038cc08c7318e44cb4c9b9a8a23fa63cc89304ea21925a6c401080e2d32631c901199a224a61ec46708c213122c9c59312dd301e49e8981036a25f25fec1c102b116f62de867496cf26844dc81b5128d2d8627484e10a8d18e631c897c87870f0c4724b4d831a05622fec0c70bf92d160858cdd16892cf617782f111392a4e64e88ea92f72b6c55c81b5142524462cd8ba68eb732743ad486b946a0c9458747ad962a2c4418f8a368c9b14dc1b4864c8a3f0bf428f464f8946013c02482f30c9d1c4e24c8d5e8ce7128c231832b09810e4e5cd83928c9b012c02783948c8b0fd454946438e261c5404145dd8f6609ec3d6443585e2196433984348b7b0d9c67f456784da065c13c849b09ad1566656866e8a3f12b41a14427970a191421344d389a6158221ac529086914762918574847f14ac11f451786ca301a17fc2ff01360d0a28ac66f0ac909862b382608a232fe431e841089af135c28884d318f1144632184cd09ad11062938ca6886b12545b3443186ce0f442928c08875f0bc41d7442588ea318a20bc5591a01)) (q (ReplayFast.packedGroup 6 0x1c403a80770282190a050c1bf002a1cd4385858b014107760b08aa0837f079c48e86c9037e01cc01d80750436079c0f281dd1562088c12c8ade83bb079c10d81bf00e601d40ee41e583ce086c0df807300ea293c0eec25903f607da0dfc589002a1cd20bfc83d0c1e3492067c0cf145a28bc18e8a2a82ef120c25084c280f7042c59a401580f61cc40bf817700e600ec03a8015036606dc0ee81e713fe1b2412c822114110056039807100ea01dc00a858d0e5631ec3214015837e00543908177007610a20bfc17702fe079400a81dd03ce07a40d7805300e600ec03a8abf0e4209640a28aa70442290a0fdc03b043e088452341f780762abc1128a4c83d307940dfc1dd0d9105fe03d873102fe05dc00a81af00a600ec55f86c90e420514554417f83ba07920bbc07b0e62120c0bb81bf0d5905de0bf827900f607a439881dd002a01cc038807500ee1b24390872b041a0ff427d851b19761a043218cef02ed07a603d873103cf120c28682a083cb01ec39841dd8906042c150891c837f321c0cf86fa834f127c68b417584da135a03dc07b02ea1b6a0a0c1410d59064613c8c4482eb014c0ba86b882ff014c35c417582ea2e2c340859517f205fc63d83b90e8505fe5c586810b2a00f420a8c9308ea1c820bac1750a4e140c02986b90e361b2413d820b1a9d05d60ba810b00762cd437d4175841e09dc29385031a9e1c6a046c20b0119050614f81748143121400b4053837e02840bf807b00a61ab436d81a703221cc40a081c98a4e19f20d3c5070a061c8400a8730832305fc05081838b1a32d20bfc0a1007a1b240df817f082a1c820bfc6ad028a05fc39883bd00f6028401d803d0e160a7c2c68ab482ff1ab40a283fd00f6014c13785f30cee19d4337863f0bd22c9c36d850b0a9e149c10585a506e608a20bbc3bb0e3505d6597863d164d05b6283831082830c8c37d41318086064208ec5310a8102ee2808bde814301ec0a0811d02da014c395813101761b640cb8d430cee19bc58d817501421b7a0bac63f07fa153c1cc8bef16b21ba4378856f0dc1028601e8caf0dc202843ad40bb826205040b68053023a1cac28d803d034a02ec3638b2f028a19dc288863f0dbe311c378840309562d1c65786ed16fe1b82098c0530e56098c098811d0e56014c28d814107fa153c0b686c9165e09bc122820b1a5905060b68053023a1cac27c851b0a9e01cc01e807502ea19d40bb825502fa1d7437786cf04de05020bec03b007a0d020a0c5e9048a082c0a0822706ea271a0bbc72b007600f40bb84810b9905de63d875c82eb247408e816d165e1b220b6c1bf0d590476398811d077a1c2a08ec731002a1c8408e872a826302ec37d411d837e1ab403d807500e6095c01d822d053e01d403982570d9200ec01e8145155a091436d411385de2f5205dc211056502861e68712811b0ff45e1405380a61cd434b82830c59014e029807b80ee01cc03a80710c85014e549839f0e55014623e845280830a7c59340158a261072004c04d009211c423481f2800f001c242800719121204004804114fa01145318015000e12045a88a5f14060c2c39f840b150101060228a63002a001c2408b5114be280c64482e7097a0a445338a8114ee06d420586b2802b121c003400994ee0b9414840078082286c0228a63000e02e405d800903d21312004c0411436001c05d80b900f601145318c8902da10ac26240078082286c0228a63191225e44bb80a1011a078c09d811302cd00160288009000e00140018053044a005464241139912011453189790082286c050808d066e0cbc0c484c4811b028c0148027011602345a98d0d059502860208a1b008a298c644803f12f225dc0f281dd03ce07a40d381e314e611cc05082eb052a13141a282e706520b2421681650bce044c3498c6c8227322408e86e30d1a09dc16281130dfd0476020803f008e0c9c24c86150d0a15b4293868b18d9033e0678b07063e2c0a067c32506422c0205ac1af038e082202ec05d015e02a405a89ef126e04744a88941019e252c21081311276002c067894b051e0cc449c894f07020af43334131815e02d44f78951015224dc08e8941019e252c2108131009217f2098c00b0802100c01d8797081624fa067c32f019d035e446827710bd033e20184050d11022614782b880b705c40c1817f01ad004616b8b5e8017002c067817902ee00441c18089026226c41fc805a8263329c0bb40d788de1004230840717fa267202fc5c901ad016e02f805b02e210042038ca712c625044cd822b02b2086c0d78cc2819f002c02f805b02e205dc008838301121004203877712da033c1158159043606bc6618950819f329c4cd409f8b6218741a9400b80220e0c04489ef0112027c0bb8011070631bc0fd817d01f610042028131006a167403289ed0b7618341578011070607ec04483f913d21d9401e84e909e20c0c4a68091038a0edc005800f12b2033c02485fd023e0e5c1c8817507d904c6044809f07f200441c1896a813f00440988303013d04c60088383011227bc008838318de05dc0fd817d011203ec09881c900ca18741c1835312d504c6008838318de05dc0fd817d011203ec01a85a10ba604c404441c9806a00cc49c417d994e07da0bbc17702fa2544008817702fa13a4270854701120e0c4a689450a7a) (q (ReplayFast.packedGroup 6 0x11ca23cc33518f211e206cca010b9e17442e289ed18fa036210bc4f3042d04b6054812c8647307419144fd8aa2347a13ec4a304f90536248814c89f7148c60644f591de22dc1e988da89e314dc69444ef87ca0cea22bc45709fe22f2191c06302de084c06f415382a60c8a190c32110d61eb2274c0af0121059e0b38aca89b703cc0768a3c89b302a405789fc82cf08ec53d413b8276059a17bc2f7183d03e607680f914d9135e1128aaa88cb20a463d883280e3119403844d3876e0efa10ac2150085134600584cd887a1b52257c18d017111ae230846f0385117e2318c20859b117c235402d805200b211cc639180e1fa20ddc00b0376250c4dc89bd070e267211bc23715c229c411d8ac6846f08e4535823714c108e611c823d15810a96256833f06760bec16641ef8bce12bc0f7409385ba102c1528092899701340c48082854b0a942d5439587ee0e52152c605054912c605980a7146912ae04289c48173012405c42e185c22c5c16b8b0e85c30b841698b12894f042c1258546836b013c1728082812706d4049409799ba025a246c40b036a1fa2008c0470021039606380e4800727b4001808e88f30cd440c445388a60fdc23c445388a6264223cc3f913e1119e11d86f288bb1174426827b1005117613b82790ff5115e1e283cd11c91156230846d062d114e1fa899488a3061468c44478312059a220c365066101d6192807486431eb4190831d146510ee4fe831f142110de50c831f14a910b62838cee885711f40ca854d05e21274215845d0c6219dc5c884d117d910ae26c84cf16c50976136819708fa134c12e44298b16111a20fc53118a510762828b7a88332a944094175832e05d2209cb3b1636083c13b8440881f11f42b3440d8b123502029cc7b00a50fee01a879a81c7031c07143ad8962354a1d5cb2d19c10e961fc8a58817302e404143a395120fe4572438384f20e0a1d0cae91a562bba1cac3f916290e4629684da870f06e420587e8870709dc3fc43818a6615021b9c46508be33fa1b6c36d113221d413a881e86db0db4402827b109d0db613c82770ff90cce3698ca30dad051e4858147066624b21abc44f09a20eaa1a9c50504d63582124c2490c5d0c3e177829f08222eac32083f50c260c3a1a0c47b19422f8219bc48309421624260405381e20e9c493805282d309ac0b443358b2e1fdc13b880086630bac1e383ac865f0bac1e38d3c86530f1c17585710ae616646264327830a103a191c48d17a10c460538bc11a450bfe29382eb0b320f1c2a783650756115422c85750cb61a0217ac2e7065e3352175c2eb03ce0bd2175c2eb078e1a1c436857085eb0f1c3438c5505ea19e42b885730c961334225855f10f90bd61e386870cf20bfc1888323172a15c42b984cd0896157c17a4323878e1a1c6284311878e1a1c32542ff878e1a1c32583c70d0e15cc3438679078e112c17f8c490ae10bfe1e3868705c621ea175c3c70d0e3154171867905fe2e542b8864b0a4a0bac43e88fb05eb21c4552886885d70d9434383c70ae213342b98455075618bc30f8d0908ae14643258c5503ce0bac1de8d4d10ce1bd417a42eb878e315417542ff9aae112c64942f5862221da175c3c705c6192c43c42e3892614720c3cba111d504d60c381348597154467d42c9940a0dfc50841cb98ce08942ec85bf0199005600a81ca858f005466542c5802a30d20a6c01502990af600a82f482ab00540aa4215802a0852097c015025d0ace00a8c988543005459b4295802a31b2148c015171100c600a80308107005404142198aae13d210bc01509de086410b819f1869015624f805484bf11d46b342498aa2145a123c211168908fe2838d62836311440d8402b8056103211ac3c7189508ce2a88cb28463140c66241f78a0207da039c3e500e508be1798356845b12c419a422b84ea08fa066c0eb019902261688088800b06e400241778b1205da114c3dd0a3d089e0858c1a8447042c60a421f821608ca021c10b045d001e021800684170f6432641fb8b122e920fbc54d184d07a62818d4e83cb128c66441dd8a9a344a00dc5050035075e2408b32837f0f1c60440cd8182033203ac0eb01820e0403a85ca82fb1f341e687ba82d31654595820d192a114412e41658a72343a0a0c04f00960da4299839081ff013c025836919b1039e53c831f14f903865e987c881bf042c11840c9977a0292050c0a118f623ac1cb87d481431f443e7839b0fa501de07f80e101ce0e1c0644019890a069c2f68403176e2f5c652801903ae2d3c64b40758b72182c04b800f057101ce00a84b10a720b1c21b890705fe05945c4836d01be0e52033c10b0f5d014e07880d8807b12045e8403b802a012c5e34019890a127c00bc35b0981005600c8017002a01cc03a8256802f00ec116401580ee050401e850100ce005402987350c5a2e8400b80a10b160a141e084870cc20f8435687170e3609b4265407780ce1bea01ec019007600f403b85cd0e4101de2408720802f06fc2c5801680e311c418b40198d92005439a807500e601c412c872b02fa1c840f28053003201d40b480770e4d05a602986b9003201d420f816903b9079602986b9003201d429a81690e4e077636d824503b905060df873080ef059c5e74071837e1cc400a8735007a105439080a1037e162c00b848700e6) (ReplayFast.packedGroup 6 0x4a2001c003004d085e00184b28343000c0d040a38006028a101c0030679076600181d880ef000c03b41fd800608620f2c003082d078e0018b6a83b7000c5cf41c1800630ea0ddc003168d06de0018ce4836b000c66941b3800607920c0c003044505ee00181da82eb000c0f1416f800619b20aec003169104a6001847281eb14cc09440f387a6090c59c83d481a7232c69d88ba819323f44318bd3112102fe24084c481671264249881a81631edc13b87b2813f13942a1400b85b2002a049c44702dd017624d820280b7179419d4039890e085a00ac0fb0191004e23e8174801b06d41c0400b861602cc04f8c80800b102c3cc4003800603d4137804f0096100420187190bfe02fa001c0150006001400985d7169a09bc2008403043e1dc40c085af01a500160018005097e115420240058126002c01c899912de27e44a9805d01e60b742358c2d169a086c0d785ad1a4e329c4da4003801600e4237840108c20704058815d036e06ec1a181b30fd2001416e805b081624fc4b081fd01e6178c0018606800b06cc00589a512da2544632817b000a03cc1fd829d0019024e68884f301be09bc005829b13a2164c31d4015812609c400a821f88c2138411c4015812609c4163800b053612fc20283b7002a087c2eb8897195e0a1427a421f985a087a138c0930712004c5a684f304e2037c20083bd09a109c62708389012609bc0098b4d09e627ea11cc4bf0ad1087e1388386836f11bc23081bd00160a6c200823882bb13cc2008407099a0572049c00b09e61004203809300260ef40db84f30126004c339821f04de0942049c2c708de13cc2008461080e024c02181c102ba10f4246409388de11841c481c10ce6024c18b44cd8ce6010a028c26d00a111ae2358387801610044ec89f912a60e1c4d341b78086057426641b3836606dc49f4405880e101409783be891b11bc23081bd0cd22d9c3ec426f84de2d82236c8890fce09b4476431788d6002c200866484df09bc56284bf062d09be137800b053611bc2008461038219cc11c426f958a16341374343801610044a389a1091a275a137cac5062e12fc18b846f08c207043398093880206ec2378461038201741a1830304de024a1a1c46d080e10141df84d3025e0d0c037806906bd024e0058967128e26844eb8375012509be279821f0cd2041413740b180ba2604058893c8b870fb414083ea87131154269431780160a6c23684610b861dc41c483170b1a134a2e1c00b053611b42008461062e170a339c00b05361184203818f17c919a6279821f08de11840de89248ccb25f44c2893d070e265a32ec7e50fc6191c3f0418191d632740c0464b890632a22ffc7230e5e10e439445f58f9231ec3de455b863e192a25dcc7b11710b162ff88948343156c0d284bb08e5009e013801d004a068416245a98bea2f9c0ab802f055113d61f68ccf07e1138e25084a307e100460bc801087eb0e3c64d43a791fa20d41228862814f13640538a0682df16a40b7438f8a3635ca1b0c3f506c103c607d80f0852b0e340278294836b1374271838e82a722c444f88cd11822de446540f78546054c0da40f181ee03c451d40a3814606b40f1434d85be0d345dd83a688bf0a9c648445788ae13d2166c01305990e9e16f83a687eb0fdc1fa8a8c859b067c24782cd08be11ca234c3eb08d1196e1438afc883f163420f436195da0fe454742498492090a101c27904060d82326c01b101d192e1698bb88c8712042604641813a2ed21a1c049009e0d0a31ec36706ca22fa31dc8291192091442a4639905a216412288e0811b14b4046461d88f61f7a30acc5d18ae313c3f94613917e31ec46a460f9182182e63d88e08a8b09dc429412982161512072c0e50251181663d889e8a8b092c2a2460184ee21622ffc91f04c621ba2fecd5d11f917ce2818505105117be6578b2104f912a62548cf08bb300f42ec854883ef083c0fb41a5834a277a259c313096517a6296820f0cb9179e25281ff19d911a60a38af088c7118c23484c08a8713b42a144318a0210c22f2c6731ab1029e26c80a7143d1156005829b08a9176e2ed839f1255176e48a891e8bb3063c0ab45d789e62d3410f45b58b6a232a137c7ab0f9609bc3d7402d844e00b410a45d5940e0fe45094395872a2a7c1fa8a9c8b43168446c83c9117917363d787cb04d61ed22e5c37b05aa0e9a158c47512050abe15882af01022412273c0ed025501860308c3889bf137c2738546812f02a404b45c98a06140428288408b8b146c332853e8b87239c461829f11490f0e1e583c28b7316e445f839f11a916ee4438be110fd16e61cd8397119116d63f1826d110509760a7803c849b2cac2ca825c8497093412545b19a2a037a2d2c4e309d61502041c35d06b6020a2d0c3cd079622ca2cbcb7516e112e6476888904d620ba259c4b309710cf62518355067a2922070c7b101c21ed22b6cc9b110e216413188e0897312e4239456794f62a142108a648a732c4458c8421159d0d0e25183428a4324bc43989308a3f2484499451d8d4e08c4355433d998e0cf2101cbaf0bb50806100820301051466552888c8a2f0814103808287b30f645d043578aca0d5c2b14511890a34e2125c24b010508c623a82308a172dd42b1866f0c562c6c3344443888623ba27fc1c50b6a348a0ecc1d903c2))))) (q (q (q (ReplayFast.packedGroup 6 0x33a07fc11515261e543bf80ff0ede2db4340859517f20ee439e41258e9203fc3a541158092013c19d871081cb16340c580e3809e012c1c680ab81561d9c1cd8756815731ec1cb8778814711ec48d8c9281270f145c84003813a000c08383be8007193c2ab84ad00020bcc08a84870006024c29b82a0812700041aa8557038212b4179811501260fa41b885ee800300042c480a28003194400040a380020fa452b809b04fa155c0da8485173a12b41178105014604fc05580e319f21442071c13701bd02ae082800106aa0fa45d0892506c2062a000c3e9027a000204ec3e90279000600083e901c5000604e81570002049463d84f9041e15741388105030e09d42da8c70813b055c000812509f202ac107827107d22e842a68bf11a420a0c2c1809d01ca137429a84bf07be2e6c152833b045a0b942af8b43083619d40f18c3f0c7a183a092c0ab00020fa45d0815711561fb413686150cde2cec40e88151a422354083834111c102ae1f48ba111d6055c000820f04e2153427c812517e2348429a87e711d22344083826d015616f446d412582ae083c40887e704ea0492000c1050fba0fa45d0888f10fe00040ab8889184619dc2f0839b110a31fc6908273100206542b7888d092e074a000c3e9174204140008c7f02ee223c444839b110905de0bb83e91742055c0bc87ed04da065c30a866f167619220bcc177000207d427c80e502ae083c0bb8271020a061c0bc827518e1061e13889230fae065c13040e587d231fc04e81ef00fa03920bbc3e9000231fc0bb8ba10bb623b2000c17707d22e842fe817707d204140008ba102f2223c63d85b482f30fa45d0826d0fda31ec3f14001850609cc0bb810507d22e840ab8001102e205440087d704e213e46734001820e05dc08283e91742055c0008179033a1854337862b1676061a0cec891115a238c40e85fb17c105e60bb810502ae06740bc80ab11d906763378b3b103a2222055c27112c900061398177020a0fa45d08157000202ac30a85fc815704140ab866f167620742b7888480032af4000889110fe223c44687dd110e09c41778c2307fe125c0ca863280030c64107881d033217e42fb8baf0bc22d942f5867b033a14ac24b870f02c208ac12081851706075407782d7015600040dc85f10436323a0dcc81d175e19ec1d382710ac9067647d8c5711f1061e40e85ba82ef07d40bb415782ae21520bcc3e9030d055e1f48ba118f6218209ac0d10fb504961368c70822b12440ce812881db04542b7832281c72e842fe4091820e173203bc091104e17344118835124a12e41e28077199a2de424c882517321fd413c8d55105101de41a80771056038c3304091906a12e441185f3105202446668c2f1041024604880e38b161192048c829097225741cb882a80ef0bc425c85970cb220dc2cc8679182620c41cd84291065019e4798831048a217202bca29143e0134511804b143a008403680ed00ce01dc5108157035e27f426c8a1900ae02440bc8a388123013c5198a3105a2012c50e83751915015e0278a33009a288c02b8a3902f20b5c33f8303004601bc1544077809a288c0258a1d13fa06e40e58a1880cf136410d804b143a286406685bf006a03b40278a33009a288c0088a38808b01145f9404380862a1a02fc3970f85010e0338a4b024a2b4c02f8ad104421f2402187ae80cf02441db8a4b15a604d456d80e300ee135c033413580be0fe43e1407781220edc52580e300ce086c03b8a690b82352418a895b055d01de02f8bf680cf292c048805f1386077c534806700ed038e02f837901c60fb4534832d06fe2b62092cc7b00be1ef2048cadd07ee1f0c02fca8700be28940488a69141602bc0928adb023e2b741fb837d026a0bd418a8ad705b6005209ac09114d2017c512811f15ba0df454383f7141602bc1838ad8824b0b7c54383f9141602bc0488a6900be289408f8add06fa0052048c05f022e289202fca87015203ec0488add023629a402f83791496030e061866680bf2a1c505808501222b740908ad5023629a41db80fb0152292c56980c100be025404b8ac31576071c18c822507d62aac5d9813481232a1c07d83f7025a173c5df80910956282a048ca8701f60fdc09685d30c4a17444f685cf177e02a44e089bf15b6282c0428091011e0c445e6847f032a0c6424e83250ca62b6416d82e7014a0de41be82cf14d2041c0928146860f0b5400a42bd838a348c5e68085060e0c34598808e83c722a446f88f111a60ff41c840e781ce286a0a7c231031504e615e8105033e195c1dc813903c6053c1de87c304631f143e587bb0f8208c43de41e1896219fa09cc2bd172e099c0cf8657027212840f08d1c868728541fb8a06857b067c63b82bd0bbe2e5c084810d006212dc22f413d827a192a19ec4830b12310219cc47b0b921582067c0cf06ea285a18bc1cd0129017e11e805f13550ad615a843f18d50c2e0258aa285bb14342c3852f0a810b1e61884130a290a7624f8992824b2ecc092857e85371bf4399826d0d5d088e111880a8523221c13687e484e311f430e426f9806224a005c0850015093e0cf8d4682bb121c0ae409f85220ce401840278902009a021c09f008508e63008886807300e468e422398f6205210fc605115508661d582e2829700f42ec85490296093c2d440278326) (ReplayFast.packedGroup 6 0x294c1568a4500c229d457d8ac915ee29445598af5015a0b4c06080eb026605cc14785a300ca16742ad85910c1a0c1414f8309010e0aec59187a080c3013c024806100db00246ac871080c31ccc19b87370d7609ec36e400580c200140f38732800b0184002873280c3002c06781790d36333c030804900ae013c03681d106420f6c35d85e700120dcc0ed87370e3a157414d850a81cb11f45bb406d95f60c7c57b406b80d201b40d2813f041100761fe83ff0f31002e067804f0092002c1e0833b064200745d087550e9a0f1c1e58124803b013c02483c106420cec3a88c7b0e8d002e073871101ca039c00e80f9019e002c00286ab19ae19843bd80fd0df1002e067806101ca039c00e80f919ae002c2f381e700431e9436281610df1002e06780e501ce007407c84a100d201b400583bd090a131c10482830d55002e06780e501ce007407c84a10c86002c0f38744801701ac034806f00da008c155802102b2033c03080e501ce007407c8cd7009e002c5878ab9161203fc4fa879f0f32120c62083bb08461d84368878114b2087412440ff853e1ac4034806d12f6082414186a08017012402b804f063e0d1c21d800b160903e63d4875503ce001200ec69b009e00740d380e7019e03e4141871100c21ca436e81610d7503e6072873680c3012402b804f009a2b2c18f8acc803b039439b80e7019e0074388820b009e012419083e10d521a8c1cd87c2803b033c00e86610d3500760738711019e039c03684c90e320074181804900d601a4027804b01fe0a0c54d8257041203e40d78061059103fe027804907da0c8207ec04900ae01ac027804d009601b412b80fd02ce0adc394401d80da335c26484a10aae1534034801d00460c0407f87790e9222843ba84f905da11ec5ef86771a06064c094848704120a0c35140ff99ae012402780270e721d0415b8b0f0e7a0fe454d4027803a008c1808cd7009e009c3a58785056e2c3c1a3877e804f128466b855717ba2f6c5e587510f46133c2808631092a0774013879c81df0fa40bb871881cf033c0a040e5819e050407280e70e220016067848318822cfc529806f00460ab40248057009e013401f804b000a02b418f843714f62b2c5828ab701d6030416c817306ea168a002c0ef004601bc1568a531612001455c40ef8092015c035804f00da127c0b28255029203f2002c04f161e012402b804d162e06e400240e781ca033c024805704e601340258711172a1a1434080e702be03fc0778163063e29fc566823b0df1058e027804d0096059c37c40ef8c7e033c139819501dd0526027804d00962c3c53f8acd06fe0522077c4990a9e013c026804b05c210bc392879907fa11d419380ef14fe119c56640ef8092015c027804d007e012c056831f063629ec565816704a603bc0e78162832b2d942a780cf0092015c027804d007e012c2b380ef033a1a3c0ca81b9161e02b422885ab0b6e033c0248057009e2c3c05683ff057a28420dcc31f08422b320cac19518d5067621c8663032b0c7c58b415f84e62e54341862909321cbc027804d02be13e42e2842f0bfd057e027804d0f3e07c421787a481cf1ccc0678ce30e520394073872e81ff039439740e78902033c0738069009e013403684c90f06118c0ec820881cf09cc5ca86830c521a1407280cf0092015c035804f00da039c06882590a7a03f6572831f15c5039e06785e7056a13e429183ff16ca12640248057009614fc635842717d203f418f8a7f04761ad40d780cf0092015c01f81cf03ba078450940e5819e013c0268049034e039419d83210a721d3a072c56b01ca0ef4073856b01fd039606780e502830124027805a81cb15ac06780e501ce14341dd838107d503962b5855d01ca0efa07fc0e50c9e32da072c3b904e6013c0d38023009201bc154841501ca03fc1da8d5902820fca07fc3db01fe057c3ba83970ec503fe07f877c82bf10943b08115872e1dca072c7950f1e230c1588503170d033e06780e5022a057a0bcc71f0e320e5c38a415f8d36013c2ae858f034e041c39483c10e3a244439b4115819e04541f0869a822b162c067857b19ae0394026803f009604540bc869b07ce065447586910f461e1c3bc86f70ea208dc21a83cf06960d240af86310b320e742cf8b650cf218dc3358c1308910656067869b07ce061e38f839b0e3105e6035806d04ad045607280cf07820f8c32781150e3105de354869d17ba1a9208ac72f09f21c745ed870c81cb045407241578f161c1c13c86c0827f013402484a503e5045629d818b073e1c52072c0cf01ca1e9c2c580e78ed21ea402781a70f4a148c3c983970ef6039c32787530c8e0ee43c440e78782013c0d387a5174e1a1430884930a46008c037874505522dcc20a87890f3e0f5c41e875281cb163439740e38b160282067c0cf01c6013c025838d0e31038e38f858b072e0e6c3b340cf81ca045406780e701c604fc2cb871e827f1e5407fc3970ed5038e071830b0ef9038e07280cf01ce0454185804f0ede1d5c07181a716fe148c3ba40e7822a1da43d487930c8e149c37c40cf81ca039c3c481150ed2033c3c940e7861603fc4618115009e0124025876b0eb21d5c1e683b901ce1cec1bf8b0c81ff045407f80cf061604de1cb876c819f008c03783b905520c2c06783cd07921df2067c04f0092)) (q (ReplayFast.packedGroup 6 0x2baa01ac03502362e3a01ac06b149e00d45488069008d01ae08d8bf680d302bc506404795be0e1457582d5008e2a4407d8ba3030a2bca033c4a502f6130a014c3f70f8500963e6810511de1024012802900d20f940334069804a0ef403488371202224c40c847508f2327a034c409004a00a41aa82f307520eb41518cae80cf0d5425182f3090a0cfc13e845302ea0a8c0384029804a0ef4466802918262402014c8bd0cde18ac1d48457048500964668029004a00644804025915e00941b283b1053e142420486310c5e166431f861f0cf210441bb8225067100a645788cd08ee00943f88145061e23ba012c83b1086211c63d8397106621142998cd1109214342c68540803f00a4012801e80b70f1c48982ea80b30ef44554019803200e60f3818a8033225c1de806b00b600642b5828b091e155403383bb033e01a468e803904ce139408682cd0386081c25a820503420a4c02c406780b600640f3806680d7016c00c856b0516079c5d480678ad6038200cc05b03ce123c64d85890caa128420683bb19be04f41de83c104a233ac142815d1682093c0868143040a056c0178301065600641d18b2900ce18ec110863917562092034c19f16aa0a2c0ff824e80b704140f3805b00d20eec2b6406983ce016c03283f51936191c25d8069065e0ef410f406984e6190419a406590aa220c5e988c880c30e0c441405b83ce0eec2c48655013a103466f813d0cc20ef42be860f08ca087c30985510c7a2cf432c862f00b607ec63d88f280b72314046885480af042c08e404f8936116a026c3fd08ea2eb2002c0050271012e002809e8073001401c4049800a03d2022c005049500fe0028082806f00141004031800a145a016c005042900ae0028072804f00140a64023800a0552010c005025d007e00282b280230014150400b800a00c2004c009001615ec2bb81810766007c0828b5507da0d54008401f800a091a005c0090b161214250855700162e3461b801f044e31a4656816f14ae008c69980090b16089c0058557021630dc02a84a1090a2e342c2802118d205bc52b8589029d008e250800b171a038c004402184ca06ea00fc00b094206045c680cb17ea089a00ec3f707f22be2005c0090af22d54004800b0af2004600281a9035630440828111021200b403d803100e2063c1538158801700242bc8c110a6a14dc275855706aa0d6c167800502160c541898217053232fc0d581a9005600c2004c2110216002c00481fd0b4a004200cc3a5147d0046008800b8942316a004c21104fe042c242800b050200442978ba10032060417b832307660022008c0050942084413f814d000a121467e8cf701be063404184c080172e4c08281110ca20fb2004c5570a5e2e842c585ed07da0d6414b8202800b00241e080050d36041c08286fd0e3a00442cc86870015004632f83af0e320f94388400b97621b72004c69b19ea09cc0838005009e012c00481e703160e3438e844106620d9c3ab4009800a1c7413980090f2611043b440098e3e0ca41e3859a800b1cdc004869b000a002c0088537018900462c581870e5d002e027801f0046012c008838d06dd00160028069009e0124037800a8023007c01183e11a5d002e11483b906bd0026002806900de1cdc2ab801106be128424283b906260ef418a81290326008420a800b0cc21a9466b8415003a154400487690ec61d1c3b08c13092a0bc423a8632801310542508be30782009c00586610012105428e40278f2600dc3a6400b89422f8c1e0862d19ae0fb42e187110016009c01bc77f0f1a08fc4614027804e00dc11f8114806f1d5c3b187610e061b9c1b3852903ed00860c580210155009e09b875880431984350839f0d510046002804f00922574114835500060efc16e80a08017335c3d2804f009a012c33086f90ef60adc5658a7b004208f41418af680130f8c1f3869e800b033c0278049001600140308011004e0c0c0048ccf0c5a2e4c01b806d078200fc1ee80ee807f1b9435e82750e0100de2c084ed0992305c03540098012041434d40098092013c3888d5900120bf40ab80370e121adc24d869509de044c38240378092013c3888d59001200dc13c86ba804f0014388864f0e190046067800b000a01840088ccf0c5a0114013804f009a0124025805714ea2bec5648af7015a0b4c1a78a510c3200d4075803e808b013c02482290e921d441cd874c804f18b466780270eda1e1c1cd877e804f18b466b804d004e04fc02284f90f461b0c61286f6804f0c0c3168b930782333c027804908e235640138748808b2e4c1e08ccf19ae04fc0268ac917b61bac35f81610ee9004600280cf002200de024804f00b61d52008c00b019e294401b821b0016033c57d804f15ee012402b80ad009a2b240258a75006a03ac06685bf00222bfa01bc00b019e2bec0278af705a6012402b80ad00c2001401b8ce314a201141a7861713da07145074045809e2bdc0258a7505a6012402b80ad00ea2bf4022861906a208d41db8785083a1b32022c04b14ea03ac01a804d159200fe0228afe806f008c0378a53156600dc1568af4806f01345648173006e013c57b804900ae012c53a803f051e294416980ad01d604c4032855b0a0618345bd82ba80c3001400580cf009e013401f80230092012c03780570e66120c6208337167e) (ReplayFast.packedGroup 6 0x17b4022806e811311e4143808880df151c03785b0825f000c002407784d601da038c0e900e21f8a096cacf15fa074451b412b820e0282047c189011d04a64258893110e2204441852716fd0496472888706a6216208ecba70832202203bc09100ed04561078114822f20e433740b598c20282047c0851a4602d40474007800e045c34c4025804a239208cc38f1ab5039e07380b081c303840c541158a5a169a05bc2071a8d01de03b882c812f02dc09585d113da021404b83470389044e1fe8501005100d61e88034809301fc03c804881fb03f44ee410d893632aa084c2f90b2a0d5a07fc0c50fee214c42c842b0fb503f61fc898881f3041c002406d872e0052000c00100d903d60008c62812300040484077800201da069c00101a503be000852081d7000423640e98002054a073c0010ffd009e000802681c700042fe40e18002176a06fc0010865033e00089b6819b00042c740cb800223d2064c0010fdd031e00088ac818b000443140c1800223ea058c001112102b600088ba8157000444d40a580022402051c0011069028600083be813f00044654031806200dc0d6409d800223b2041c00111c50196041800480b300044db851e808300042da4039894a00dc2614019800209bc480400f8002003a00ac00111ad002646c885704ee2212000c1e70002006402c87ec8003000400a800910520cf44664015801215ac0328001030620a2004c3bd001200541dd860a802b0024241858d18820eec000882c8013005419e8041014200e400a8009193501060c18014801315ac197818300820024222404184e631640828c7b0bb900560008039013a028463d8833002a0104418401590660d94602862f0c3e18c45b28611078e15ac283829f002a34240d8816d083e0cca04ec0a1013e0004415809d0a6e07ec418804108c9028610f80010306209204fc0a1031602840c1809e814300040508397105102861bc8cb50b1a16e2032cc2b00c9027e000882e813b000441b408d87ae31ca044cafd07ee2a5a02fc23911c900060f3800080830ef400c858d0295000600c80590436155447587ed00020f041de83bb119222ac470890d0c6218fc02088f30912144c02f88ff011a0cbc0c9808904e6138c09480b107e2099c17d848a80bf001402c88c9000223ac1f38d768003016400c88eb000a0eec470805f01121fb446483bd115611fc48686310c6a2ebc04688ff0002041445c888f09fa09a468388f8811b016446488ab00321fb431f804111e6144c244847f0436023447c829d19e6346a046c3ff09260b2a02fc3c7078a23fc00088b880b314ec02f80590315017e02f800507ce19c202fc08d0a76017a046cc7b1855009601288f6811300643f681971a15021e25d88b081070a0c111407b8b72062a03ac105000901ce1e188cf078e2362038c023118900261fa8c9b00ca041c2b68d5b0012032202fcc7b00c901661cd86128013002463d888e801331ec4308277065e0162002c7bd0f8601cc03a80710f8e17d43e187bd00be1f2c28180050f820d9403d80090f9901ee29181be800b01c43e385f5000a1ee402f87cb0f7a140c1ec87cd022211145bd40758bea1f0c00287b90f7a1eec03a84290f8a05fc1cb87c107b21efa03ac0710f8e1f0c02f87cb000a1ee43de87cd02fa15645fc40718bea1f0c02f87cb000a1ee43de81a7197a10543e2829f00e2028c3dd40718f861ef42b7807280bf079c2fa400587721ef402f85f500ea00143dd800987c62e82002c7bd00e201d43e187c11a4a166433c83bd0f96128400487af165e00143d540758f821f343e183bd0f96356c29387b080bf017c3de4073872e1efa038c7bd00be0ef41dc80710f861ef40398c7b0f9101ce5d0842907c608c2038c7b50f861ef43e683bd0f96140c1dc87c1185e1ec202fc05f0f7d01be2988b4280db0b1428f401d803a191454a406b806233a2034c4790cb5014e13b8218808f09dc1078527058d00d6292836717d619bc2b2844b089e2f52007c925001d00a62a985e8804f096c5e2401588ee0c3a002c0270009003e034801516520054014800f14de293c06080eb006a2d6c5484035868a293c69a8375062a0e8459f84d280532bc41fb8a90802b005457582d5149e00a401a800f14de03040294015805200d469a8cbd062a2bbc00a8a90806b003c53785c1149d00a65488029001e29bc5138a4e8053003c537837f15d60de469a8399008e23aa007c069149e2a4407d806b006a00a40078a29025a16cc3c8400f801e031c08b80e880d301a45484035952200d457883f7152203ec0078029006a2bc464e818b1a6a011c57582d506f6172c31086270c12186c15c828d0e5a01b4577404798022c8458e8c830951003e0078d35006a2bc454883f71185003e01a8af115220fdc1bc8029001e0c0c023831515dd011e07d80b703f232741a6400f808e2a4407d803515e20fdc1bc802905aa029431086230c1227b404482b915d20a34007806f15de0ba41548a91060613a4506406f86f200a416a8a9101f600d457883f7014a189c30d806d816e0d42014c06d00520c6401a8119020e2e4c2344029952200d40148af080db2a4401a8af107ee00d44618c9d11d614cc69a806d163a1502036caf115d60e2c18e836b0e5a2bba00ac0b705be0052035ca91006a0fdc5784047997a))) (q (q (ReplayFast.packedGroup 6 0x54003800500ea03e401183e500b201d402180cd078e0bac03485991a6e000c4868000802b005403a8026802b008c02180f901060bac2cc8015015a349404f40158046010c07c8083078e01d40588015154a012429980c1009a152c06283ff0a460b8c06480cb041e014c340842d00810056041804305d6166400a865100050036043800c804b23c427d88c4803b03e4050827d057e295c00e85330a2212bc05c803d094e009200ec02300fe01f403c80330a6600741b483d7011a041c088838b021e00ec161802d01ae00d406a8ae707ee2a2a00ec0330046031c001801d07ca001200ec355090a14cc251827d14ae114c06d81750116012c0d481a3014a02f400e400b86aa01e403e84a3082a02fc153820904ba002a047cc19007d00ce011803f072e01aa00bc4a5090a005c0194089812e0032036c1090c060102033c573188602ca032c0d111b9009e067802700c900e622e80d8806f02f400480ce803701b404f400d800e001400d800d01ba019c0448037007102260118005020a0222033c53317f6152200dc005020a023c01180890046071c00d8343146e001427f83030255006e0038023072a2edc01c84bd000a019c189812a8033006c00c40478036011a00fc01b003d022600d808880e3006c03840e5803604a2071c01b01cd009600d802481b3006c47240598036016202fc01b00bd035e00d84448003006c0004073803601ca06ac01b01e9033600d80ee8187006c07440278036009a05ec01b08f102be00d81468157006c6a240a980360332053c01b10c9029600d8286813b006c47f409780360faa04ac01b07dd021e00d83f080f7006c449406b80362362032c01b0155010e00d80a4807f006c4664039894a001462d812a8067121401c4007800a04ac0328007003603341ca8022800f021c0358065000a01ec00d80cd153e03ec057831516160b6c1ad835d060600cc1bc809515060374082803f02e2025c02180071745025e00d8123050e28dc0e384fe812b006c0668a5b17fe1702021cafd146e13fc0e6812d0996010a034c01b00d1021e00d8c9b00460f34043408f8036168401140858036115a035c01b00ca03341a1802280cb006c0358005019a023c03283db01420c0c1bc80d501e2047c053808480cb006c002802300ca0faa047c01b00d6001406680230b722904011837907b6170433380a11532171c181831513da17540e2811f143d021606180d909cd01ae00d8005019a01ac08d811f143901ae00d8005019a008c090811b14ba29d426d80a9140a021418b804316ae025c04a85cf0ba229fc0e88bbf13da02f40478a6480cb0f6c2dc403580360a22015c01b1179008e0c5801b00561f9c01180f9000a041444488db11de027442d8353105e034400f88e708622342015c01b01f200140828889005600d446d88ef013a093400986810932124c2b888b711d20f4455288d0806b006c03a84428057006c01a88ee80470014083818b0036008c015825b06da236c408801b11de027420787e700ca1a041ea8b85116e2a944744065813a16540b4882f01a2304c473404d890e128c1ac806a8047008c015c0751111008e026801b04b60db404e88d111b62044292836707a2126c2ba86830d020be45958bcb0322000c417802b01d6008c473811310b500ae595802a809b23bc00dc005009a006c071404d97420f9c06b401b803601340c5401b825e006c026c58b01ae1984002401b80ea021c00280f90c1e040400d804c80a3220c11f888a809b0e7c441401b85e216e425084f104e6040427c80e5041e31ec03280510fc612740cc801b08ca013406888c4809b153402640e5878a16e425084f104e6348407c806510aa03fc00d823f18321194072885c820316e407c84a1111e001427888e1078a03e4470827300ca066400d842b1192097c41987ed183223cc072c0230005002e0818101001501b6036809c81af18b40978ba101f204841f640c78606028205dc0830c9a20b205bc6510141016e1b2805a806b149c42d402b903a216a00ccc1311ee006406880f5185220da00cc01918ba1fc2004c3c700121a045b481090c06000c5cc804080130f1c1948ba701ae0ca42c580090056212c2938c0d110500ae13b802b10ae2dc401a850104da04d442e402b84ee00ac00f854501ca1f6a004c329016e01dc28580350a8a2a9400440b79096208c293850517b22dc44408aa5110901be2c58005008f020c0828047024a20b2023c8db0106221c0238b990fca01bc34085951a862302037c88711ca08e442c8b851aa22ec446f88b50782302c039404791b6221c472800300de2374068804680df221c47280bb0cde2c6c03780478522011c42c406f910e239442c801f00e62ec200ac01517c2020a022c015072e027a001c0c7000a011400188a107ce2e8410f4003808a000c280806e80072294001839b1155000e02280f9000a228c1b3810510fe1534214862d114e0a0c001885107fa11d4403889d04660452022c045115d01be45384f9085222aa022c005020a214443f80c7008a0d4c412404590a221fc1318277041e149c063856b1156227c69f850303d2228c3ef88a5089a03441b188a71142109423a8107115230cc552817c803f066c24381ff037a0544607801f016e14cc022816b03d607b4144812702460a52022c10b0582) (ReplayFast.packedGroup 5 0x7941eb821300420b0c658400f800e00040548003003e03b4002853302060042005c0f9001a008c04180ad05e2009c02d809e800f0014005800701f20054005c005020e003c03b80010152002400b820d0032002c05d40198006003400080a900460f1c084850b00ba1a0408e4017801a008c41687f5078e0424340804e801f003c0028017020e221a00bc003001a00040548023078e0424285868111022e9c28c400f801a008c0488887001e22342918d5b1105003e00680910012221c00080a9000614cc552888116ee11d4445850f00a9002e0378038800703e400680010152008c0058003003601cc00b863d16d2003c26a8c09174e13dc28088c7118a14c40eb4017804603e400c400f80460f1c60c400b80460114005807501f2002600680010152008c03780090009002e03a80f9001a008c005806101c6140c01c8b71101a2212005c0f9001602bc006800f01f2008c00b801991820e5c467401781f2008c057800d05d60ca431e85990d02024c30188b08027221c44080f31105003e06f85730d020be400680d30105002e07c802306aa1444005809508a606ca005c2f3000202a42888355090a003c1038c610026356407b800b0545004e0078511040a0d5403a800d0046004c0528335027603f40da4013800202a42f6811f0bdd003e00080a90a2201d467e800f0136026467c820909be02040c681b5006200f401782ad195d003e00080a901f214441798355090a356400785ed164202d2007c48500c634c401e82a319710036006800300ea010c011803f001e00ac1dc80d9022e0062007c043007e140c011800d000601d403d83b901b200641b286750cde18ac007806b0cb2116401480a6801f0004054800507ca0072006c07500860004054802301f2036400c82ef0cde18ac32c806b007e2c7c1e0801d010900060028107005a0004011800d11c2027408c88c8801b000405b8085001e000c006808f01b100360078003016e003404280010026030c60c8046801f02dc0068089176e00cc0098105002e012400781b70626179a009c0b7001a004c407880b020a202405e80f28027008c00080b7011214cc04280750026009401c82791102152c02840258be6310c34085950ac6157c03b844f110e016c4414013816e126c000808500ea004c02b80d1017a019c34085951826009446e40138046000404280bd01ca03fc00985270cb900ce042800101b200fc01582430b3219e403a8018805b02ac29d8023000a00b41e381070c1d00b60028001020e146c27c853b164a183a000c005000e000407c80158086008c04180a3018a0bfc04f4007820a009a000c01501c2)) (q (ReplayFast.packedGroup 2 0x23042818015001a021444388590392317c3f2847500c9004e0038005020e002c0118015001a0f1c19480130d0209342ca8603182601c200ac0010152041c0068023006e017a005c00b000e003c00a80010152000c2888533094e00141aa82f307ca0e4c52b4015801600040548003000e0284008c10b0a66) (q (ReplayFast.packedGroup 1 0x44004400b802a035a004c0230016004c006800f00120f1c194806d0d0100260058291001a00244438859101e04343f240138016001c00281070026) (ReplayFast.packedGroup 0 0x140828003000202a400380130016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17584 : (runProg 6 (evenMask 217) (s17584,get4 s17584 0) p17584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h64 h77 h78 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u110 (R u78 (R u77 Z682 77) 78) 110)
  have u74 := (R u110 (R u78 (R u77 Z685 77) 78) 110)
  have u70 := (R u110 (R u78 (R u77 Z687 77) 78) 110)
  have u94 := (R u110 (R u78 (R u77 Z688 77) 78) 110)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17584 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5222 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 Z1215 120),(R (R (R Z6747 u64 64) u70 70) u74 74),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u121 (R u117 Z2538 117) 121),Z3613⟩,⟨⟨(R u68 Z173 68),(R (R Z5510 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1595,(R Z7290 u116 116),Z1595,Z1595⟩,(R u120 (R u117 Z2780 117) 120),Z3882⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z5652 u32 32) u96 96),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1919,Z7797,Z1919,Z1919⟩,(R u57 Z2951 57),Z4380⟩,⟨⟨(R u4 Z987 4),(R Z6302 u80 80),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2207,Z3259,Z4626⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1300,(R Z6958 u64 64),Z1300,Z1300⟩,Z2623,Z3725⟩,⟨⟨Z329,(R (R Z5589 u32 32) u96 96),Z329,Z329⟩,⟨Z1735,Z7490,Z1735,Z1735⟩,(R u120 (R u117 Z2834 117) 120),(R (R Z4084 u15 15) u106 106)⟩,⟨⟨(R u77 Z747 77),(R Z5788 u106 106),(R u77 Z747 77),(R u77 Z747 77)⟩,Z1986,(R u57 Z3003 57),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),(R Z6362 u94 94),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u44 Z2256 44),Z3353,Z4692⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5376 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1367,(R (R (R Z7081 u64 64) u74 74) u80 80),Z1367,Z1367⟩,Z2680,Z3782⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1799,Z7582,Z1799,Z1799⟩,(R u120 (R Z2906 u116 116) 120),Z4224⟩,⟨⟨Z859,(R Z5978 u70 70),Z859,Z859⟩,Z2028,(R (R Z3099 u108 108) u116 116),Z4496⟩,⟨⟨(R (R Z1126 u70 70) u94 94),(R Z6491 u64 64),(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,Z2401,Z3418,(R (R (R Z4983 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1472 u13 13),Z7221,(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u117 Z2738 117),Z3840⟩,⟨⟨(R Z540 u91 91),(R (R Z5629 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u4 Z1837 4),Z7699,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2932 121),(R Z4326 u91 91)⟩,⟨⟨Z935,(R Z6114 u74 74),Z935,Z935⟩,Z2083,(R Z3180 u64 64),(R Z4568 u106 106)⟩,⟨⟨Z1164,Z6602,Z1164,Z1164⟩,Z2443,Z3540,(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5236 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1229 u96 96),(R Z6795 u70 70),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2560,Z3642⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7443 u64 64) u80 80),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 Z2784 117),Z3886⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z5717,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1936,(R Z7807 u64 64),Z1936,Z1936⟩,(R u57 Z2955 57),Z4420⟩,⟨⟨(R u68 Z1002 68),(R Z6316 u80 80),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2235,(R u120 Z3292 120),Z4644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1313,(R (R Z7000 u64 64) u94 94),Z1313,Z1313⟩,Z2639,Z3732⟩,⟨⟨(R u4 Z339 4),(R (R Z5593 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1760 u106 106),(R Z7502 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2844 117),(R Z4112 u15 15)⟩,⟨⟨(R Z756 u80 80),Z5808,(R Z756 u80 80),(R Z756 u80 80)⟩,Z2004,(R u57 Z3013 57),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z6406,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2295,Z3373,Z4732⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5417,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1420 u32 32),(R Z7098 u74 74),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2692 u56 56),Z3795⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1813,(R Z7604 u64 64),Z1813,Z1813⟩,(R u120 (R Z2910 u116 116) 120),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z888,(R Z5998 u70 70),Z888,Z888⟩,Z2035,(R (R Z3103 u108 108) u116 116),Z4520⟩,⟨⟨Z1134,Z6502,Z1134,Z1134⟩,Z2406,Z3425,(R (R (R Z4988 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5462 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1505,(R Z7237 u64 64),Z1505,Z1505⟩,(R u117 Z2744 117),Z3861⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z7747 u64 64) u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2936 121),(R Z4334 u91 91)⟩,⟨⟨Z966,(R Z6138 u74 74),Z966,Z966⟩,(R u121 Z2121 121),(R Z3206 u94 94),(R Z4584 u106 106)⟩,⟨⟨Z1174,Z6630,Z1174,Z1174⟩,Z2447,Z3566,(R (R Z5121 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1268 121),(R (R Z6868 u64 64) u70 70),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2585,Z3675⟩,⟨⟨(R Z250 u14 14),(R (R Z5519 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u65 Z1689 65),(R (R (R Z7452 u64 64) u80 80) u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2789 117),Z3962⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z5731,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R Z1949 u46 46),(R Z7831 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2976 121),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),(R Z6328 u80 80),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2239 u108 108),Z3319,(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5346 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1338 u74 74),(R Z7015 u64 64),(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R Z2661 u116 116),Z3738⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1764 u106 106),(R (R Z7530 u64 64) u94 94),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2848 117),(R Z4152 u106 106)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5837,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z2012,(R u121 Z3027 121),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z1082,Z6426,Z1082,Z1082⟩,(R (R Z2320 u13 13) u46 46),Z3380,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z7144 u64 64) u74 74),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u53 Z2725 53),Z3806⟩,⟨⟨Z464,(R (R (R Z5618 u32 32) u96 96) u112 112),Z464,Z464⟩,⟨(R u4 Z1822 4),(R Z7642 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2917 57),Z4292⟩,⟨⟨Z901,(R (R Z6022 u70 70) u116 116),Z901,Z901⟩,(R Z2055 u56 56),(R u57 (R u53 Z3122 53) 57),Z4544⟩,⟨⟨Z1146,(R Z6530 u64 64),Z1146,Z1146⟩,Z2413,Z3470,(R (R (R Z5014 u15 15) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5479 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1526 u14 14) u32 32),Z7259,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u117 Z2751 117),Z3874⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R Z5638 u32 32) u96 96),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨(R u53 Z1885 53),(R (R Z7767 u64 64) u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2942 121),(R Z4350 u91 91)⟩,⟨⟨Z970,(R Z6174 u80 80),Z970,Z970⟩,(R u44 Z2140 44),(R Z3234 u64 64),Z4599⟩,⟨⟨Z1180,Z6664,Z1180,Z1180⟩,(R Z2451 u112 112),Z3585,(R (R Z5126 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5246 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),(R (R Z6900 u64 64) u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2609 u116 116),Z3691⟩,⟨⟨Z316,(R Z5571 u112 112),Z316,Z316⟩,⟨Z1706,(R (R Z7467 u64 64) u80 80),Z1706,Z1706⟩,(R u53 Z2820 53),(R (R (R Z4071 u15 15) u32 32) u96 96)⟩,⟨⟨(R u77 Z743 77),(R (R Z5769 u106 106) u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1977,(R (R Z7852 u64 64) u116 116),Z1977,Z1977⟩,Z2999,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6346 u64 64) u80 80),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u44 Z2245 44),Z3337,Z4676⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5353 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1347,(R (R Z7036 u64 64) u116 116),Z1347,Z1347⟩,Z2668,Z3763⟩,⟨⟨(R u68 Z366 68),(R (R Z5605 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1787,(R Z7556 u64 64),Z1787,Z1787⟩,(R u120 Z2899 120),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z5958 u70 70) u74 74),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2024,(R u121 Z3039 121),Z4472⟩,⟨⟨Z1093,(R Z6454 u94 94),Z1093,Z1093⟩,(R u110 (R u78 Z2383 78) 110),Z3386,(R (R (R Z4979 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1446 u96 96),(R (R Z7162 u64 64) u74 74),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u53 Z2731 53),Z3833⟩,⟨⟨(R Z515 u15 15),(R (R Z5624 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1831 4),(R Z7672 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2926 57),(R Z4314 u91 91)⟩,⟨⟨Z913,Z6078,Z913,Z913⟩,(R u120 Z2062 120),(R u121 (R u117 Z3148 117) 121),(R Z4560 u106 106)⟩,⟨⟨Z1157,(R (R Z6566 u64 64) u94 94),Z1157,Z1157⟩,Z2439,Z3493,(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5500 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1568,Z7275,Z1568,Z1568⟩,(R u53 Z2760 53),Z3878⟩,⟨⟨(R u4 Z563 4),(R (R Z5644 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 Z1907 117),Z7784,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2947 57),(R Z4364 u91 91)⟩,⟨⟨(R u4 Z980 4),Z6224,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2189,Z3244,Z4612⟩,⟨⟨(R Z1205 u56 56),(R (R Z6710 u64 64) u116 116),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u44 Z2472 44),Z3594,(R (R Z5212 u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5227,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u120 Z1218 120),(R Z6761 u70 70),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u121 (R u117 Z2544 117) 121),Z3620⟩,⟨⟨(R u68 Z174 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1599,(R Z7291 u64 64),Z1599,Z1599⟩,(R u120 (R u117 Z2781 117) 120),Z3883⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R Z5687 u112 112),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨Z1924,Z7800,Z1924,Z1924⟩,(R u57 Z2952 57),(R Z4384 u106 106)⟩,⟨⟨(R u4 Z989 4),(R Z6306 u80 80),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2230,Z3261,Z4628⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5327 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1302,(R Z6970 u64 64),Z1302,Z1302⟩,Z2633,Z3726⟩,⟨⟨Z330,(R (R Z5590 u32 32) u96 96),Z330,Z330⟩,⟨Z1736,Z7492,Z1736,Z1736⟩,(R u120 (R u117 Z2835 117) 120),(R Z4088 u15 15)⟩,⟨⟨Z748,(R Z5789 u112 112),Z748,Z748⟩,Z1990,(R u57 Z3010 57),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u117 Z1062 117),Z6370,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u44 Z2264 44),Z3355,Z4700⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5381 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1394,(R Z7083 u74 74),Z1394,Z1394⟩,Z2681,Z3786⟩,⟨⟨(R u1 Z395 1),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1802,(R Z7586 u116 116),Z1802,Z1802⟩,(R u120 (R Z2907 u116 116) 120),Z4244⟩,⟨⟨Z864,(R Z5982 u70 70),Z864,Z864⟩,Z2029,(R Z3100 u116 116),Z4502⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R Z6492 u64 64),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,Z2402,Z3420,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1473 u13 13),Z7224,(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u117 Z2740 117),Z3854⟩,⟨⟨Z541,(R (R Z5630 u32 32) u96 96),Z541,Z541⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z7717 u64 64),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R u121 Z2933 121),(R Z4327 u91 91)⟩,⟨⟨Z942,(R Z6118 u74 74),Z942,Z942⟩,(R u57 Z2086 57),(R (R Z3181 u46 46) u64 64),(R Z4572 u106 106)⟩,⟨⟨Z1165,Z6606,Z1165,Z1165⟩,Z2444,Z3546,(R (R (R Z5117 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1239 57),(R (R Z6828 u64 64) u70 70),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2576,Z3647⟩,⟨⟨(R u65 Z213 65),(R (R Z5515 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7444 u80 80) u94 94),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2785 117),(R Z3915 u91 91)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z5718 u112 112),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1937,(R Z7816 u64 64),Z1937,Z1937⟩,(R u57 Z2956 57),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z6318 u80 80),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2236 u108 108),(R u120 Z3295 120),Z4648⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5343 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,Z7009,Z1329,Z1329⟩,Z2658,Z3733⟩,⟨⟨(R u4 Z340 4),(R (R Z5595 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1761,(R Z7511 u64 64),Z1761,Z1761⟩,(R u117 Z2845 117),(R Z4116 u15 15)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5814,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,Z2005,(R u57 Z3014 57),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),(R Z6410 u94 94),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2316 u46 46),Z3375,(R (R (R Z4908 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1435,(R (R Z7117 u64 64) u74 74),Z1435,Z1435⟩,(R u53 Z2721 53),Z3799⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1814,(R Z7617 u64 64),Z1814,Z1814⟩,(R u120 (R Z2911 u116 116) 120),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z894,(R Z6002 u70 70),Z894,Z894⟩,Z2039,(R (R Z3104 u108 108) u116 116),Z4524⟩,⟨⟨Z1135,Z6506,Z1135,Z1135⟩,Z2407,Z3427,(R (R (R Z4989 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5464 u91 91) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1507,Z7242,Z1507,Z1507⟩,(R u117 Z2745 117),Z3866⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1871,(R (R Z7753 u64 64) u94 94),Z1871,Z1871⟩,(R u121 Z2937 121),(R Z4336 u91 91)⟩,⟨⟨(R Z967 u91 91),(R Z6146 u74 74),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u121 Z2123 121),Z3211,(R Z4588 u106 106)⟩,⟨⟨Z1177,(R Z6646 u116 116),Z1177,Z1177⟩,(R Z2448 u112 112),Z3575,(R (R Z5122 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5242 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1270 121),(R (R Z6873 u64 64) u70 70),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2606,Z3677⟩,⟨⟨(R Z254 u14 14),(R (R Z5520 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u65 Z1692 65),(R Z7455 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2817 53),Z3971⟩,⟨⟨(R u77 Z637 77),(R Z5737 u112 112),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u110 Z1952 110),(R (R Z7832 u64 64) u116 116),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z2977 121),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨Z1023,(R Z6338 u80 80),Z1023,Z1023⟩,(R Z2240 u108 108),Z3321,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5349 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z7021 u64 64),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,(R Z2662 u116 116),Z3739⟩,⟨⟨(R u4 Z347 4),(R (R Z5599 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1765,(R Z7538 u64 64),Z1765,Z1765⟩,(R u120 Z2893 120),Z4167⟩,⟨⟨(R u1 Z814 1),Z5872,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2014,(R u121 Z3028 121),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z1087,(R Z6442 u116 116),Z1087,Z1087⟩,(R u110 Z2322 110),Z3382,(R (R Z4963 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7155 u74 74),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u53 Z2726 53),Z3808⟩,⟨⟨(R Z466 u14 14),(R (R Z5620 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u4 Z1825 4),(R (R Z7651 u64 64) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2918 57),Z4295⟩,⟨⟨Z903,(R (R Z6026 u64 64) u70 70),Z903,Z903⟩,(R Z2056 u56 56),(R u57 (R u53 Z3123 53) 57),Z4548⟩,⟨⟨Z1151,(R Z6538 u94 94),Z1151,Z1151⟩,Z2415,Z3471,(R (R Z5018 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5486 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1553,Z7262,Z1553,Z1553⟩,(R u117 Z2752 117),Z3875⟩,⟨⟨(R u4 Z557 4),(R (R Z5640 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u117 Z1900 117),(R (R (R Z7768 u64 64) u94 94) u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2943 121),(R Z4352 u91 91)⟩,⟨⟨(R u4 Z973 4),Z6202,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2145,(R Z3235 u64 64),Z4600⟩,⟨⟨Z1181,(R Z6666 u116 116),Z1181,Z1181⟩,(R Z2452 u112 112),Z3589,Z5135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5263,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1288,Z6914,Z1288,Z1288⟩,(R Z2610 u116 116),Z3692⟩,⟨⟨Z322,Z5586,Z322,Z322⟩,⟨Z1712,(R (R Z7473 u64 64) u80 80),Z1712,Z1712⟩,(R u53 Z2821 53),(R (R (R Z4072 u15 15) u32 32) u96 96)⟩,⟨⟨(R u77 Z744 77),(R (R Z5772 u106 106) u112 112),(R u77 Z744 77),(R u77 Z744 77)⟩,Z1981,(R u57 Z3000 57),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z6350,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u44 Z2248 44),Z3341,Z4683⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5362,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1349,(R (R Z7038 u74 74) u80 80),Z1349,Z1349⟩,Z2669,Z3775⟩,⟨⟨(R u68 Z367 68),(R (R Z5606 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1788,(R Z7577 u64 64),Z1788,Z1788⟩,(R u120 Z2900 120),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5962 u70 70),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2025,Z3052,(R Z4476 u106 106)⟩,⟨⟨(R (R Z1123 u70 70) u94 94),Z6462,(R (R Z1123 u70 70) u94 94),(R (R Z1123 u70 70) u94 94)⟩,(R u110 (R u78 Z2384 78) 110),Z3413,(R (R (R Z4980 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1447,(R (R Z7171 u64 64) u74 74),Z1447,Z1447⟩,(R u53 Z2735 53),Z3835⟩,⟨⟨Z523,(R (R (R Z5625 u32 32) u96 96) u112 112),Z523,Z523⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z7677 u64 64),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,(R u57 Z2929 57),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z914,(R Z6098 u64 64),Z914,Z914⟩,(R u120 Z2068 120),(R u121 (R u117 Z3149 117) 121),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z1158,Z6570,Z1158,Z1158⟩,Z2440,Z3495,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5501 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1571,(R Z7277 u64 64),Z1571,Z1571⟩,(R u53 Z2761 53),Z3879⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R Z5645 u32 32) u96 96),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨(R u117 Z1909 117),(R Z7786 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2948 57),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),(R Z6226 u116 116),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u44 Z2194 44),Z3247,Z4616⟩,⟨⟨(R (R Z1207 u32 32) u56 56),(R (R Z6712 u64 64) u116 116),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2507,Z3596,(R Z5214 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5228 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u120 Z1221 120),(R (R Z6763 u64 64) u70 70),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R u121 (R u117 Z2550 117) 121),Z3635⟩,⟨⟨(R u1 Z176 1),(R (R Z5512 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z7292 u64 64) u116 116),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u120 (R u117 Z2782 117) 120),Z3884⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z5699,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1925,(R Z7802 u64 64),Z1925,Z1925⟩,(R u57 Z2953 57),Z4388⟩,⟨⟨(R u4 Z990 4),(R (R Z6310 u80 80) u94 94),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2233,Z3263,Z4632⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5340 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1305,(R Z6981 u64 64),Z1305,Z1305⟩,Z2634,Z3727⟩,⟨⟨Z333,(R (R (R Z5591 u32 32) u96 96) u112 112),Z333,Z333⟩,⟨Z1738,(R Z7500 u64 64),Z1738,Z1738⟩,(R u120 (R u117 Z2836 117) 120),(R Z4092 u15 15)⟩,⟨⟨Z750,Z5795,Z750,Z750⟩,Z1995,(R u57 Z3011 57),(R (R Z4449 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),(R Z6394 u116 116),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u44 Z2266 44),Z3357,Z4704⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5389,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1398,(R Z7087 u74 74),Z1398,Z1398⟩,Z2690,Z3787⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1805,Z7597,Z1805,Z1805⟩,(R u120 (R Z2908 u116 116) 120),Z4248⟩,⟨⟨Z882,(R Z5986 u70 70),Z882,Z882⟩,Z2030,(R Z3101 u108 108),Z4508⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z6494 u94 94),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,Z2403,Z3422,(R (R (R Z4985 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u77 Z1487 77),(R Z7226 u64 64),(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R u117 Z2741 117),Z3858⟩,⟨⟨(R Z543 u91 91),(R (R Z5631 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1848 68),(R Z7722 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2934 121),(R Z4328 u91 91)⟩,⟨⟨Z956,(R Z6126 u74 74),Z956,Z956⟩,(R u57 Z2089 57),(R (R Z3182 u46 46) u64 64),(R Z4579 u106 106)⟩,⟨⟨Z1167,(R Z6622 u116 116),Z1167,Z1167⟩,Z2445,Z3548,(R (R Z5119 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5238 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z6847 u64 64) u70 70) u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2581,Z3651⟩,⟨⟨(R u65 Z214 65),(R (R Z5516 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1659,(R (R Z7447 u80 80) u94 94),Z1659,Z1659⟩,(R u117 Z2786 117),Z3931⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z5724,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1940,Z7820,Z1940,Z1940⟩,(R u121 Z2973 121),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R Z6322 u80 80),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2237 u108 108),(R u120 Z3301 120),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5344 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1335 u74 74) u94 94),Z7010,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,Z2659,Z3735⟩,⟨⟨(R u4 Z341 4),(R (R Z5596 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1762 u106 106),Z7514,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2846 117),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5822 u112 112),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,Z2008,(R u57 Z3015 57),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z1070,Z6418,Z1070,Z1070⟩,(R (R Z2318 u13 13) u46 46),Z3376,(R Z4934 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5423 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1436,(R (R Z7127 u64 64) u74 74),Z1436,Z1436⟩,(R u53 Z2722 53),Z3801⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1815,(R Z7622 u64 64),Z1815,Z1815⟩,(R u57 Z2914 57),Z4284⟩,⟨⟨Z895,(R Z6006 u70 70),Z895,Z895⟩,Z2052,(R u57 (R u53 Z3110 53) 57),(R Z4528 u112 112)⟩,⟨⟨Z1137,Z6510,Z1137,Z1137⟩,Z2409,Z3430,(R (R (R Z4990 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5470 u91 91) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1509,(R Z7247 u64 64),Z1509,Z1509⟩,(R u117 Z2747 117),Z3868⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u53 Z1874 53),(R Z7756 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2938 121),(R Z4338 u91 91)⟩,⟨⟨(R Z968 u91 91),(R (R Z6162 u74 74) u116 116),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u121 Z2125 121),(R Z3232 u64 64),Z4592⟩,⟨⟨Z1178,(R Z6652 u64 64),Z1178,Z1178⟩,(R Z2449 u112 112),Z3577,(R (R Z5124 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5244 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1271 121),(R (R Z6882 u64 64) u70 70),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2607 u116 116),Z3684⟩,⟨⟨(R Z302 u15 15),(R Z5549 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u65 Z1698 65),(R Z7458 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2818 53),(R Z4068 u15 15)⟩,⟨⟨(R u77 Z651 77),(R Z5759 u106 106),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u110 Z1961 110),(R Z7841 u64 64),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 Z2979 121),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u53 Z1027 53),(R Z6340 u80 80),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2241,Z3331,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5350 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z7026 u64 64),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,(R Z2663 u116 116),Z3741⟩,⟨⟨(R u4 Z351 4),(R (R Z5600 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1771,(R Z7545 u64 64),Z1771,Z1771⟩,(R u120 Z2894 120),(R Z4196 u91 91)⟩,⟨⟨(R u65 Z840 65),Z5923,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2016,(R u121 Z3036 121),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z1088,(R Z6446 u64 64),Z1088,Z1088⟩,(R u110 Z2323 110),Z3384,(R (R (R Z4966 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1444 u91 91),(R (R Z7157 u64 64) u74 74),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u53 Z2728 53),Z3823⟩,⟨⟨Z493,(R (R Z5622 u32 32) u96 96),Z493,Z493⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z7659 u64 64),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u57 Z2921 57),Z4303⟩,⟨⟨Z908,(R Z6042 u80 80),Z908,Z908⟩,(R u120 Z2059 120),(R u121 (R u117 Z3136 117) 121),Z4552⟩,⟨⟨Z1155,(R Z6546 u94 94),Z1155,Z1155⟩,Z2418,Z3472,(R Z5026 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5493 u91 91) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1564,(R Z7264 u64 64),Z1564,Z1564⟩,(R u53 Z2758 53),Z3876⟩,⟨⟨(R u4 Z560 4),(R (R Z5641 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 Z1903 117),(R Z7775 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2945 121),(R Z4359 u91 91)⟩,⟨⟨(R u4 Z976 4),Z6210,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u44 Z2151 44),Z3237,Z4604⟩,⟨⟨Z1182,(R Z6669 u64 64),Z1182,Z1182⟩,(R u44 Z2459 44),Z3591,(R (R Z5195 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1296,(R Z6916 u64 64),Z1296,Z1296⟩,Z2611,Z3696⟩,⟨⟨Z327,(R (R Z5587 u32 32) u96 96),Z327,Z327⟩,⟨Z1726,(R (R Z7478 u64 64) u80 80),Z1726,Z1726⟩,(R u53 Z2822 53),(R Z4076 u15 15)⟩,⟨⟨(R u77 Z745 77),(R Z5781 u106 106),(R u77 Z745 77),(R u77 Z745 77)⟩,Z1982,(R u57 Z3001 57),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z6354,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u44 Z2249 44),Z3351,Z4684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5374 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1358,(R (R Z7052 u64 64) u74 74),Z1358,Z1358⟩,Z2670,Z3778⟩,⟨⟨(R u68 Z379 68),(R (R Z5607 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1789,Z7579,Z1789,Z1789⟩,(R u120 Z2901 120),Z4212⟩,⟨⟨(R u65 Z851 65),(R (R Z5970 u70 70) u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2026,(R u44 Z3072 44),(R Z4488 u112 112)⟩,⟨⟨(R Z1124 u94 94),(R Z6486 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u110 (R u78 Z2394 78) 110),Z3415,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1469,(R (R Z7201 u64 64) u80 80),Z1469,Z1469⟩,(R u53 Z2736 53),Z3837⟩,⟨⟨Z526,(R (R Z5626 u32 32) u96 96),Z526,Z526⟩,⟨(R u4 Z1834 4),(R Z7686 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2930 121),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨Z915,(R Z6100 u64 64),Z915,Z915⟩,(R u120 Z2072 120),Z3158,(R Z4566 u106 106)⟩,⟨⟨Z1161,Z6580,Z1161,Z1161⟩,Z2441,Z3498,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5506 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1593,Z7280,Z1593,Z1593⟩,(R u53 Z2762 53),Z3880⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R (R Z5650 u32 32) u96 96),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨(R u117 Z1911 117),(R Z7795 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2949 57),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u4 Z984 4),(R Z6294 u80 80),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u44 Z2196 44),Z3256,Z4620⟩,⟨⟨(R (R Z1208 u32 32) u56 56),(R (R Z6730 u64 64) u70 70),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R u57 (R u53 Z2512 53) 57),Z3601,(R (R Z5215 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5235 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u120 Z1224 120),(R (R (R Z6792 u64 64) u70 70) u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u121 (R u117 Z2551 117) 121),Z3637⟩,⟨⟨(R u1 Z187 1),(R (R Z5513 u32 32) u96 96),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7433 u64 64) u80 80),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u120 (R u117 Z2783 117) 120),Z3885⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R Z5715 u106 106),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1928,Z7805,Z1928,Z1928⟩,(R u57 Z2954 57),Z4392⟩,⟨⟨(R u68 Z999 68),(R Z6314 u80 80),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2234,Z3291,Z4640⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5341 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1311,(R Z6991 u64 64),Z1311,Z1311⟩,Z2635,Z3729⟩,⟨⟨(R u4 Z335 4),(R (R Z5592 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1744,Z7501,Z1744,Z1744⟩,(R u117 Z2843 117),(R Z4100 u15 15)⟩,⟨⟨Z751,(R Z5801 u112 112),Z751,Z751⟩,Z1999,(R u57 Z3012 57),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u117 Z1065 117),(R Z6398 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u44 Z2267 44),Z3359,Z4724⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5402 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1415 u32 32),(R (R Z7094 u64 64) u74 74),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R Z2691 u56 56),Z3789⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1808,Z7599,Z1808,Z1808⟩,(R u120 Z2909 120),(R Z4254 u91 91)⟩,⟨⟨Z885,(R (R Z5990 u70 70) u94 94),Z885,Z885⟩,Z2032,(R (R Z3102 u108 108) u116 116),(R Z4516 u106 106)⟩,⟨⟨Z1129,Z6501,Z1129,Z1129⟩,Z2404,Z3424,(R (R (R Z4986 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5451 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1495 u94 94),Z7235,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u117 Z2742 117),Z3860⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1851 68),(R Z7738 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2935 121),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R Z964 u91 91),(R (R Z6130 u74 74) u94 94),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u57 Z2095 57),(R Z3183 u46 46),(R Z4580 u106 106)⟩,⟨⟨Z1172,(R Z6626 u64 64),Z1172,Z1172⟩,Z2446,Z3550,(R (R (R Z5120 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5239 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1248 57),(R (R Z6855 u64 64) u70 70),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2582,Z3671⟩,⟨⟨(R Z249 u14 14),(R (R Z5518 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z7450 u80 80) u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2788 117),Z3950⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R Z5725 u112 112),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R Z1945 u46 46),(R Z7822 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2974 121),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z6326 u80 80),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2238 u108 108),(R (R Z3313 u96 96) u112 112),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z7013,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R Z2660 u116 116),Z3737⟩,⟨⟨(R u4 Z345 4),(R (R Z5597 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1763 u106 106),(R Z7521 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2847 117),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5835,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,Z2010,(R u121 Z3026 121),(R (R Z4460 u32 32) u96 96)⟩,⟨⟨Z1076,Z6422,Z1076,Z1076⟩,(R (R Z2319 u13 13) u46 46),Z3378,(R (R (R Z4939 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5424 u91 91) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z7136 u64 64) u74 74) u94 94),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u53 Z2724 53),Z3803⟩,⟨⟨(R Z462 u14 14),(R (R Z5617 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1816,(R Z7631 u64 64),Z1816,Z1816⟩,(R u57 Z2916 57),Z4290⟩,⟨⟨Z897,(R Z6018 u70 70),Z897,Z897⟩,(R Z2053 u56 56),(R u57 (R u53 Z3116 53) 57),Z4536⟩,⟨⟨Z1141,(R Z6526 u116 116),Z1141,Z1141⟩,Z2412,Z3469,(R (R Z5012 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5471 u91 91) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1518,(R (R Z7256 u64 64) u94 94),Z1518,Z1518⟩,(R u117 Z2748 117),Z3873⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u53 Z1879 53),(R (R Z7758 u64 64) u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2941 121),(R Z4346 u91 91)⟩,⟨⟨(R Z969 u91 91),(R (R Z6166 u64 64) u74 74),(R Z969 u91 91),(R Z969 u91 91)⟩,(R Z2131 u106 106),(R Z3233 u64 64),(R Z4596 u112 112)⟩,⟨⟨Z1179,Z6662,Z1179,Z1179⟩,(R Z2450 u112 112),Z3583,(R (R Z5125 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5245 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1279 121),(R Z6898 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2608 u116 116),Z3690⟩,⟨⟨(R Z303 u15 15),Z5564,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z7460 u64 64) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2819 53),(R (R (R Z4070 u15 15) u32 32) u96 96)⟩,⟨⟨(R u77 Z742 77),(R (R Z5768 u106 106) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R Z1973 u70 70),(R (R Z7842 u64 64) u116 116),(R Z1973 u70 70),(R Z1973 u70 70)⟩,(R u121 Z2981 121),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6342 u80 80) u116 116),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u44 Z2243 44),Z3335,Z4674⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5351 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1346,(R Z7035 u64 64),Z1346,Z1346⟩,Z2665,Z3756⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1782,(R Z7551 u64 64),Z1782,Z1782⟩,(R u120 Z2895 120),Z4200⟩,⟨⟨(R u65 Z843 65),(R Z5954 u70 70),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2022,(R u121 Z3037 121),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z1090,(R Z6448 u64 64),Z1090,Z1090⟩,(R u110 (R u77 Z2325 77) 110),Z3385,(R Z4976 u15 15)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7160 u74 74),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u53 Z2729 53),Z3830⟩,⟨⟨(R Z514 u15 15),(R (R Z5623 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u4 Z1828 4),(R Z7666 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2922 57),Z4311⟩,⟨⟨Z911,Z6070,Z911,Z911⟩,Z2060,(R u121 (R u117 Z3142 117) 121),(R Z4556 u106 106)⟩,⟨⟨Z1156,(R (R Z6562 u94 94) u116 116),Z1156,Z1156⟩,Z2438,Z3489,(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5496 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1566,Z7269,Z1566,Z1566⟩,(R u53 Z2759 53),Z3877⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z5642 u32 32) u96 96),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨(R u117 Z1905 117),(R Z7781 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2946,(R Z4360 u91 91)⟩,⟨⟨(R u4 Z978 4),Z6222,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2161 u46 46),Z3243,Z4611⟩,⟨⟨(R Z1203 u32 32),(R Z6670 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u44 Z2461 44),Z3593,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5297 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1299,(R (R Z6945 u64 64) u80 80),Z1299,Z1299⟩,Z2613,Z3710⟩,⟨⟨Z328,(R (R (R Z5588 u32 32) u96 96) u106 106),Z328,Z328⟩,⟨Z1729,(R (R Z7487 u64 64) u80 80),Z1729,Z1729⟩,(R u120 (R u117 Z2833 117) 120),(R Z4080 u15 15)⟩,⟨⟨(R u77 Z746 77),(R Z5786 u106 106),(R u77 Z746 77),(R u77 Z746 77)⟩,Z1984,(R u57 Z3002 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R u117 Z1058 117),Z6358,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u44 Z2254 44),Z3352,Z4688⟩⟩,⟨⟨⟨Z88,(R (R Z5375 u106 106) u112 112),Z88,Z88⟩,⟨Z1363,(R (R Z7079 u74 74) u80 80),Z1363,Z1363⟩,Z2674,Z3780⟩,⟨⟨Z387,(R (R (R Z5608 u32 32) u96 96) u106 106),Z387,Z387⟩,⟨Z1796,Z7580,Z1796,Z1796⟩,(R u120 Z2905 120),Z4220⟩,⟨⟨(R u65 Z854 65),(R Z5974 u70 70),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2027,(R Z3074 u64 64),Z4491⟩,⟨⟨(R Z1125 u70 70),(R Z6489 u64 64),(R Z1125 u70 70),(R Z1125 u70 70)⟩,(R (R u110 (R Z2395 u106 106) 110) u112 112),Z3417,(R (R (R Z4982 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1471 u13 13),Z7212,(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R u117 Z2737 117),Z3839⟩,⟨⟨Z532,(R (R Z5627 u32 32) u96 96),Z532,Z532⟩,⟨(R u44 (R u4 Z1836 4) 44),(R (R Z7696 u64 64) u94 94),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,(R u121 Z2931 121),(R Z4322 u91 91)⟩,⟨⟨Z926,(R (R Z6110 u74 74) u80 80),Z926,Z926⟩,(R Z2078 u112 112),(R (R Z3179 u46 46) u64 64),(R Z4567 u106 106)⟩,⟨⟨Z1163,(R Z6597 u64 64),Z1163,Z1163⟩,Z2442,Z3538,(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5509 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1594,(R Z7282 u64 64),Z1594,Z1594⟩,(R u53 Z2763 53),Z3881⟩,⟨⟨(R u68 Z580 68),(R (R Z5651 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u117 Z1913 117),(R (R Z7796 u64 64) u116 116),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2950 57),Z4379⟩,⟨⟨(R u4 Z986 4),(R Z6298 u80 80),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u44 Z2198 44),Z3258,(R Z4624 u112 112)⟩,⟨⟨(R u120 Z1212 120),(R (R Z6734 u70 70) u74 74),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u57 (R u53 Z2518 53) 57),Z3603,(R Z5220 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17584 ok17584)
