import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s26886 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139649654775854) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 138555109769292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 693632414249074702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 846767995719483430) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 8043564137036567134252) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 1022421578547707918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 855771900063236116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564533) (lf 990906273539784784) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 1135009372356165678) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1022435874480783408) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 936836693490270230) (lf 51133264076869) (lf 51133264076869)) (lf 3440925)) (node (node (lf 6241624077) (lf 7896134305132256542774) (lf 6241624077) (lf 6241624077)) (node (lf 9224227824150620029098) (lf 8117261023746805940236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832836769) (lf 7305757414586021543962) (lf 14832836769) (lf 14832836769)) (lf 3457359))) (node (node (node (lf 1597587) (lf 139651668025420) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 138555109785678) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 7969786151448175050766) (lf 127007486173379) (lf 127007486173379)) (node (lf 893005) (lf 7674737344151785357360) (lf 893005) (lf 893005))) (node (node (lf 112711552868493) (lf 8412535047308448284716) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458762415) (lf 846759199962005526) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 6789194534027151147028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905574121656)) (node (node (lf 118207768879251) (lf 1135026964542472238) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 972880880249536572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 828744801116946454) (lf 119311441649815) (lf 119311441649815)) (lf 3326247)) (node (node (lf 1288081174635429910) (lf 8043699252721969889338) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 103916399665325) (lf 7674638245168773726220) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 8117540254620284813338) (lf 1859779) (lf 1859779)) (lf 3359067))) (node (node (node (lf 1237127) (lf 17046339591) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 17047715924) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 7674728318260832927758) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 8117540271112959230008) (lf 7449927759) (lf 7449927759))) (node (node (lf 927837190414786694) (lf 136350985257004) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318457409704) (lf 96767761473584) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912858300559) (lf 7969840197942238478356) (lf 114912858300559) (lf 114912858300559)) (lf 9335178535360133824700)) (node (node (lf 10805780631) (lf 7600977391653600460852) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 124808529166416) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 7969930271034297679894) (lf 16711885001) (lf 16711885001)) (lf 3424567)) (node (node (lf 55528894341157) (lf 1135024766324490298) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341815) (lf 8117450174931155845132) (lf 4228341815) (lf 4228341815)) (node (lf 8707908163813707907236) (lf 990893083829436472) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3506535))) (node (node (node (lf 1253509) (lf 139653278654564) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 139654890029156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107553867) (lf 7674521155976508391444) (lf 6107553867) (lf 6107553867)) (node (lf 958547) (lf 7674737351848366751806) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 7527082325669036064814) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1044959919126413348) (lf 12550824099) (lf 12550824099)) (node (lf 14027448521) (lf 990873288190951444) (lf 14027448521) (lf 14027448521)) (lf 3293449)) (node (node (lf 120409073868939) (lf 1117012566435643444) (lf 120409073868939) (lf 120409073868939)) (node (lf 9150418326558640242840) (lf 6936642381429482881036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1126020317460381850) (lf 738675007592628250) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227973)) (node (node (lf 8412526040113556504708) (lf 1117005970976391244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 466993) (lf 8117234003248553295886) (lf 466993) (lf 466993)) (node (lf 13282128667113555558440) (lf 1044949473497514064) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 139650056749061) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 981897974504915022) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 855771899660582926) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 8560118009296671146032) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 1144009974406823980) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 1022399588717477908) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301387) (lf 972865490375082004) (lf 121510062301387) (lf 121510062301387)) (lf 16712114357)) (node (node (lf 3556974613) (lf 8043699246124900122670) (lf 3556974613) (lf 3556974613)) (node (lf 134702322458773) (lf 1022420481854636088) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1044923084547358742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3408159)) (node (node (lf 1279072875734794252) (lf 136351656345654) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 9224227823600260169882) (lf 846764700271607820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120960776274080) (lf 846761398649716762) (lf 120960776274080) (lf 120960776274080)) (lf 3244369))) (node (node (node (lf 172037) (lf 981897977524863054) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 138552827101268) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 6936804512115580141582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 8117540266714912718896) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 8412553061706957799468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 1130507970141470742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 8117360107336654782484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007707)) (node (node (lf 963853893275631750) (lf 139654889586734) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957911) (lf 138001326522428) (lf 101717107957911) (lf 101717107957911)) (node (lf 972895731106496662) (lf 7674692293861860409366) (lf 972895731106496662) (lf 972895731106496662)) (lf 3457325)) (node (node (lf 10805772432) (lf 1144026468021010490) (lf 10805772432) (lf 10805772432)) (node (lf 103916332548268) (lf 6936804511016068513804) (lf 103916332548268) (lf 103916332548268)) (node (lf 64328208785445) (lf 828752502127525924) (lf 64328208785445) (lf 64328208785445)) (lf 3490139))) (node (node (node (lf 204805) (lf 138552827101189) (lf 204805) (lf 204805)) (node (lf 12550791339) (lf 1144039664039788630) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 8117504219226196017166) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 855787289602146364) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473615) (lf 8412697176895033917484) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 124807321747518) (lf 97318323159184) (lf 97318323159184)) (node (lf 936862535504150670) (lf 8117423157731438084116) (lf 936862535504150670) (lf 936862535504150670)) (lf 140204511707326)) (node (node (lf 12416393365) (lf 1144026467618357300) (lf 12416393365) (lf 12416393365)) (node (lf 3825639449) (lf 720654015100207116) (lf 3825639449) (lf 3825639449)) (node (lf 52233044189211) (lf 747685509408800794) (lf 52233044189211) (lf 52233044189211)) (lf 3391803)) (node (node (lf 88255274414894044227608580) (lf 1135026965347778618) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866543) (lf 936825694615896076) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 990895282852692028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342697))) (node (node (node (lf 1384593) (lf 16913465477) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 17047716088) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 720660612706942996) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 990896377935134782) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1144013273075974190) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 1022420480646676518) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 6936669408524805292054) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244303)) (node (node (lf 119859250946186) (lf 1144039661758087220) (lf 119859250946186) (lf 119859250946186)) (node (lf 94905178124558541550665770) (lf 6789077436038792790028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869901) (lf 7010555466210603302938) (lf 6241869901) (lf 6241869901)) (lf 3162439)) (node (node (lf 56628540153895) (lf 138552155996236) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713411) (lf 6493929531958414721038) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899593) (lf 1044956070567280732) (lf 136904835899593) (lf 136904835899593)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 138550948438074) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 1135024767666667598) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 87970460450830) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958059) (lf 7674692308155511570480) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 810742496564248620) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1022420479438716948) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 6493992585651732906004) (lf 121510062301381) (lf 121510062301381)) (lf 7986798679)) (node (node (lf 810731505810817156) (lf 1135020367472607278) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 855787289937690684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 7231916392896497319958) (lf 52232775721031) (lf 52232775721031)) (lf 3178789)) (node (node (lf 4228079631) (lf 1144031965310795830) (lf 4228079631) (lf 4228079631)) (node (lf 499771) (lf 936836692819181580) (lf 499771) (lf 499771)) (node (lf 120960776274080) (lf 7674728324857902694426) (lf 120960776274080) (lf 120960776274080)) (lf 3490133))) (node (node (node (lf 1220741) (lf 139651802259534) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 139652607197268) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 7674692289463813898254) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 7674692312553558081592) (lf 16980484301) (lf 16980484301))) (node (node (lf 5301739535) (lf 7896125292435443646508) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 124805308432410) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 7231952420594004721684) (lf 44535523106831) (lf 44535523106831)) (lf 2056411)) (node (node (lf 1253401) (lf 1144014372990271540) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 1044959920871243838) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691760790363645214744) (lf 8560136009401529499670) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3457327)) (node (node (lf 11476967587) (lf 1117005969768431674) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 7010609501709550452748) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 846773497706807344) (lf 130307766132901) (lf 130307766132901)) (lf 3375461))) (node (node (node (lf 598041) (lf 1026940570734198874) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1144039664308224090) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 720658413683654676) (lf 14564270277) (lf 14564270277)) (node (lf 16040714415) (lf 7969885255928744820796) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 1117018063456993324) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 15235022942) (lf 3959873587) (lf 3959873587)) (node (lf 1071970524325265550) (lf 7674737328758622568468) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3449251)) (node (node (lf 14564139161) (lf 1144027567130001460) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297269) (lf 7010402336126691033100) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584816600607743361050) (lf 855771900465889306) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522875)) (node (node (lf 125906229436579) (lf 1117019163908161594) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044470) (lf 8560280119092047478796) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407277777063) (lf 104464342827070) (lf 131407277777063) (lf 131407277777063)) (lf 3539307))) (node (node (node (lf 1646761) (lf 17047715973) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 1022418279878557708) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 7231817312605183361044) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 8560226106682844512324) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 1144014372587618350) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1022418282294476848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 693636812295585814) (lf 6107619411) (lf 6107619411)) (lf 3293461)) (node (node (lf 4093861909) (lf 139654621200436) (lf 4093861909) (lf 4093861909)) (node (lf 94905178124557991190806554) (lf 7305586270103599759372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766861) (lf 8117360110635189665818) (lf 139103053766861) (lf 139103053766861)) (lf 3342663)) (node (node (lf 88859811120685952352403462) (lf 1117010369022967884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 8117243010447808053262) (lf 14161633475) (lf 14161633475)) (node (lf 9150634525732254580904) (lf 8117360116132747804708) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 1035922479140667397)))) (node (node (node (node (lf 1204363) (lf 963882479503720524) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 1144034165944696910) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 7674593210272011567118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 8560136023695180660784) (lf 2056363) (lf 2056363))) (node (node (lf 5167521805) (lf 1144013272941756460) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155303) (lf 124804502634516) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 8117306064141126238228) (lf 130306155323533) (lf 130306155323533)) (lf 136905641238713)) (node (node (lf 98966248267908) (lf 139649654358062) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339772796967) (lf 891816086956720188) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 8117360108436166410262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326245)) (node (node (lf 6375530511) (lf 138555109589046) (lf 6375530511) (lf 6375530511)) (node (lf 4094074925) (lf 6789194529629104635916) (lf 4094074925) (lf 4094074925)) (node (lf 811075) (lf 891797394923503642) (lf 811075) (lf 811075)) (lf 3211609))) (node (node (node (lf 188423) (lf 126452763508820) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 138553900974164) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 7674701296663068655630) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 8560136028093227171896) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 8412643133699505373228) (lf 113811198697611) (lf 113811198697611)) (node (lf 401453) (lf 124804905287706) (lf 401453) (lf 401453)) (node (lf 100949364581849158054887438) (lf 828743701605318676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1139548161054703836)) (node (node (lf 3825410069) (lf 8486340042399976734772) (lf 3825410069) (lf 3825410069)) (node (lf 855785096552530070) (lf 1044959921273897028) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384969) (lf 855766398881218582) (lf 14564384969) (lf 14564384969)) (lf 3424565)) (node (node (lf 1351717) (lf 1035930175722389562) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 7231979437793722482700) (lf 4228309039) (lf 4228309039)) (node (lf 130307497435301) (lf 96767761432624) (lf 130307497435301) (lf 130307497435301)) (lf 3506533))) (node (node (node (lf 1253511) (lf 1035953265466703877) (lf 1253511) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 1117019166726733924) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143177) (lf 6936651393026784149524) (lf 15638143177) (lf 15638143177)) (node (lf 860209) (lf 8117540273311982485564) (lf 860209) (lf 860209))) (node (node (lf 14026940559) (lf 138555109507116) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 846766896543399972) (lf 12148170899) (lf 12148170899)) (node (lf 5436465169) (lf 8117504222524730900500) (lf 5436465169) (lf 5436465169)) (lf 3178761)) (node (node (lf 745499) (lf 1117010367412355124) (lf 745499) (lf 745499)) (node (lf 136901614280857) (lf 5534689831825006821388) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126020867820241098) (lf 990879889287249946) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3506497)) (node (node (lf 125906229502117) (lf 139654621249594) (lf 125906229502117) (lf 125906229502117)) (node (lf 516145) (lf 6789068429939049660430) (lf 516145) (lf 516145)) (node (lf 1044962122311188646) (lf 1044942876427747396) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3482023))) (node (node (node (lf 1812045835) (lf 6862972516317008347180) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884109) (lf 1022435872064864268) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140421) (lf 738678309751390228) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859763) (lf 8560226107782356140102) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 7896044228741662457902) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 1022421580829409328) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 846764700942696470) (lf 14698569923) (lf 14698569923)) (lf 3277079)) (node (node (lf 6241624091) (lf 7600977392753112088630) (lf 6241624091) (lf 6241624091)) (node (lf 103916399648923) (lf 720660612170072076) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376087639) (lf 8117396139432208695322) (lf 6376087639) (lf 6376087639)) (lf 3457357)) (node (node (lf 127005338427555) (lf 1135026966555738188) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734412161093) (lf 6936669404126758780942) (lf 46734412161093) (lf 46734412161093)) (node (lf 909355) (lf 6936768496512700645414) (lf 909355) (lf 909355)) (lf 1026916381478387758))))) (node (node (node (node (node (lf 548869) (lf 1035926877187244037) (lf 548869) (lf 548869)) (node (lf 8486322021408760414342) (lf 139654621397068) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 792721504877281294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 7674737338654227218470) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 8412499018511429255212) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1130507969604599822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 882793497827508244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852433461) (lf 8560280156475442823248) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 1144016571610906670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 124806381682736) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 972865490509299734) (lf 51133264076821) (lf 51133264076821)) (lf 3473693)) (node (node (lf 1279072875734843412) (lf 1117005969499996214) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 9224227824150620029082) (lf 693631314737446924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832771233) (lf 7674692296060883664922) (lf 14832771233) (lf 14832771233)) (lf 3490127))) (node (node (node (lf 1597603) (lf 139651668041804) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 139654621413454) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 8117360104038119899150) (lf 127008023044291) (lf 127008023044291)) (node (lf 892973) (lf 8117459201921619902512) (lf 892973) (lf 892973))) (node (node (lf 774698310208405636) (lf 1144014372453400620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 1022420479572934678) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 6936768486617095995412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905573990584)) (node (node (lf 118209782161559) (lf 1117018063591211054) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 1022435875286089788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 7010609507207108591638) (lf 118211661586583) (lf 118211661586583)) (lf 3375405)) (node (node (lf 1288081174635429902) (lf 8486421110491804434490) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 139100906021045) (lf 8117360102938608271372) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 972862188216320026) (lf 1859747) (lf 1859747)) (lf 3391835))) (node (node (node (lf 1368199) (lf 17046757460) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 1135026967226826838) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 882783598598979598) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 7231979464182001549372) (lf 7449927727) (lf 7449927727))) (node (node (lf 927837190347636870) (lf 139649520140332) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 124806382223408) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405666967751) (lf 8117414150532183326740) (lf 131405666967751) (lf 131405666967751)) (lf 17114808558)) (node (node (lf 12416393367) (lf 8043699249423435006004) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 1044959922079203408) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 8560226081394077073430) (lf 16711884953) (lf 16711884953)) (lf 3473719)) (node (node (lf 88253503491431971867082756) (lf 1144031965579231290) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 882782499087351820) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 101165807943736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178857))) (node (node (node (lf 1384581) (lf 138553900974085) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 138555109982310) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 7969669061156398088212) (lf 13893214411) (lf 13893214411)) (node (lf 958515) (lf 891817186132803646) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 8043591159733843034158) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1022413883576811558) (lf 12550824083) (lf 12550824083)) (node (lf 14027448465) (lf 8560280123490093989908) (lf 14027448465) (lf 14027448465)) (lf 3326217)) (node (node (lf 102264984453258) (lf 1135026964945125428) (lf 102264984453258) (lf 102264984453258)) (node (lf 1116994424628641944) (lf 666609716973174796) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1810525) (lf 8117315074638915878938) (lf 1810525) (lf 1810525)) (lf 3260741)) (node (node (lf 8412526040113757855876) (lf 1144027568740614220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1441185969646010416) (lf 666610816484802574) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 136904835916005) (lf 118757993988184) (lf 136904835916005) (lf 136904835916005)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139650057412660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 136353266958414) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 936836692953399310) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 7010609521500759752752) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 6862999537914772619308) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 124805308383252) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 990879888884596756) (lf 114912724082829) (lf 114912724082829)) (lf 16980549861)) (node (node (lf 5704458261) (lf 1117004869451481134) (lf 5704458261) (lf 5704458261)) (node (lf 6936804533563976614036) (lf 1022421581366280248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 6494001593950499291158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3473695)) (node (node (lf 1812127759) (lf 139650191228982) (lf 1812127759) (lf 1812127759)) (node (lf 1548349) (lf 855771899526365196) (lf 1548349) (lf 1548349)) (node (lf 14765719712) (lf 7674701303260138422298) (lf 14765719712) (lf 14765719712)) (lf 3375445))) (node (node (node (lf 303109) (lf 1026933973664432206) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 139652338729044) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 7674674275065304383502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 990888681353740336) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891648401540) (lf 8486340038001930223660) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 1022424877619511318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 792714904586289172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007675)) (node (node (lf 7896026202252887867526) (lf 8043600170231632674868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 1044938474623098940) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761685827734) (lf 7969840199041750106134) (lf 118761685827734) (lf 118761685827734)) (lf 3506477)) (node (node (lf 2617548835) (lf 927843783457488954) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198964) (lf 7010591487311040937996) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280644) (lf 846766900637040676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539291))) (node (node (node (lf 335889) (lf 138552827101191) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 138555109851222) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 8560226076996030562318) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 7969876248729490063420) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 1117012565898772524) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 124807724400708) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 855765299369590804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3162371)) (node (node (lf 14563877013) (lf 8043708256622689763380) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 6493893502061884063756) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961290) (lf 792721505682587674) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440955)) (node (node (lf 95119098552483) (lf 1144034164602519610) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551833775) (lf 8560226075896518934540) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563847118798886) (lf 103364831199292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359083))) (node (node (node (lf 1646737) (lf 16913465479) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 138001326563388) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 6493947549655459119124) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 7674737355146901635140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 6863008546213539004462) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 1022421580158320678) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 7010456384819777716246) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 981886983751221386) (lf 1135033562014990388) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665754) (lf 6936651388628737638412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 7231916395095520575514) (lf 6241820749) (lf 6241820749)) (lf 3211591)) (node (node (lf 56628540203047) (lf 139651667624012) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 6936651389728249266190) (lf 14161584323) (lf 14161584323)) (node (lf 1117020816129425608) (lf 127554087092318) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 138550948454458) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 1144031966921408590) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 1044923084010487822) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859787) (lf 7969840213335401267248) (lf 1859787) (lf 1859787))) (node (node (lf 1140957195) (lf 8043591158634331406380) (lf 1140957195) (lf 1140957195)) (node (lf 91277957943850287122137102) (lf 1022424877485293588) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 6936714443421567451156) (lf 130306155323589) (lf 130306155323589)) (lf 7986798647)) (node (node (lf 83572884127876) (lf 981880382318870574) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857884217955877012) (lf 1022421581634715708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 7305703369191469744150) (lf 52232775720983) (lf 52232775720983)) (lf 3195173)) (node (node (lf 6375563279) (lf 1117012566569861174) (lf 6375563279) (lf 6375563279)) (node (lf 33539064504365) (lf 990879888347725836) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 8117450182627737239578) (lf 1859683) (lf 1859683)) (lf 3424599))) (node (node (node (lf 1351813) (lf 117656670355540) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 136354743484500) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 8117414147233648443406) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 7969840217733447778360) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301985295) (lf 1117004869317263404) (lf 5301985295) (lf 5301985295)) (node (lf 3288719405) (lf 846761398985261082) (lf 3288719405) (lf 3288719405)) (node (lf 52232238784527) (lf 7674674278363839266836) (lf 52232238784527) (lf 52232238784527)) (lf 2056379)) (node (node (lf 1677910037) (lf 7527109350565335220276) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 1022431477776384068) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691760790363645214744) (lf 7231979443291280621590) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3506479)) (node (node (lf 12013838499) (lf 1135020368277913658) (lf 12013838499) (lf 12013838499)) (node (lf 4228341815) (lf 7674692288364302270476) (lf 4228341815) (lf 4228341815)) (node (lf 134705812644037) (lf 855780696961564720) (lf 134705812644037) (lf 134705812644037)) (lf 3391845))) (node (node (node (lf 598057) (lf 1035947767908483077) (lf 598057) (lf 598057)) (node (lf 24741897609229) (lf 138555109883994) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 6051207677487115059220) (lf 15638012101) (lf 15638012101)) (node (lf 1144045712428351662) (lf 891816086621175868) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9731956877) (lf 1135032461966475308) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 16845635678) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 8117459186528457113620) (lf 1712209) (lf 1712209)) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 981883680853753908) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297257) (lf 7674485122781442850828) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825607806998102042) (lf 882793498230161434) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3350935)) (node (node (lf 99517413531813) (lf 1135033562417643578) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044462) (lf 5534689832924518449166) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 936856485370658884) (lf 128108608413863) (lf 128108608413863)) (lf 3285391))) (node (node (node (lf 7379454317793767374980) (lf 17047715847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 846753702403866636) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 7674539170375017906196) (lf 14698504331) (lf 14698504331)) (node (lf 2056419) (lf 990899676470018116) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 7527109347266800336942) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 846773493613166640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 747685509140365334) (lf 14698602707) (lf 14698602707)) (lf 3326229)) (node (node (lf 6241345557) (lf 139654889635892) (lf 6241345557) (lf 6241345557)) (node (lf 105016045559987) (lf 7969669056758351577100) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353229) (lf 792718203121172506) (lf 16980353229) (lf 16980353229)) (lf 3375437)) (node (node (lf 127005338443943) (lf 1135024767532449868) (lf 127005338443943) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 675618015739559950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117020816129196200) (lf 7674674287159932289060) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 136350985658412)))) (node (node (node (node (lf 1335435) (lf 1026932874152804428) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 1117018065738694734) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 6936768483318561112078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 855780692532379696) (lf 1663147) (lf 1663147))) (node (node (lf 5167751181) (lf 7527091331768779194412) (lf 5167751181) (lf 5167751181)) (node (lf 97318524477583) (lf 1044959918052671508) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 738671709057744916) (lf 130306960629957) (lf 130306960629957)) (lf 136905641107641)) (node (node (lf 1237015) (lf 1135024765519183918) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 1022425979681292348) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 792716004097916950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162407)) (node (node (lf 6375858199) (lf 139654621216822) (lf 6375858199) (lf 6375858199)) (node (lf 499765) (lf 6936768482219049484300) (lf 499765) (lf 499765)) (node (lf 811043) (lf 8117504225823265783834) (lf 811043) (lf 811043)) (lf 3227993))) (node (node (node (lf 319495) (lf 16644087892) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 139653412601940) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 8117423154432903200782) (lf 5436416069) (lf 5436416069)) (node (lf 909415) (lf 855785090578890808) (lf 909415) (lf 909415))) (node (node (lf 783705509597364358) (lf 1117005968828907564) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526761) (lf 137999044821018) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929465358) (lf 7010609506107596963860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1139548161054703804)) (node (node (lf 5972893717) (lf 1116994974249336884) (lf 5972893717) (lf 5972893717)) (node (lf 828762948696850582) (lf 1022431477910601798) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711885015) (lf 7674728322658879438870) (lf 16711885015) (lf 16711885015)) (lf 3522869)) (node (node (lf 55528894275619) (lf 136351924781114) (lf 55528894275619) (lf 55528894275619)) (node (lf 516151) (lf 7674701295563557027852) (lf 516151) (lf 516151)) (node (lf 134705543946405) (lf 1044931881311469616) (lf 134705543946405) (lf 134705543946405)) (lf 3408231))) (node (node (node (lf 1384583) (lf 136354743754852) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1144040764490956900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 7010438369321756573716) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 972880879913992252) (lf 7047094321) (lf 7047094321))) (node (node (lf 10805715085) (lf 139654621134892) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1022424878559035428) (lf 12550856883) (lf 12550856883)) (node (lf 5436448785) (lf 936830092662407188) (lf 5436448785) (lf 5436448785)) (lf 3211529)) (node (node (lf 6107389979) (lf 1135024765921837108) (lf 6107389979) (lf 6107389979)) (node (lf 833265998702641304) (lf 5682263784414951669772) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020867820241050) (lf 87971265757210) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 139654889685050) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094107697) (lf 6936642382528994508814) (lf 4094107697) (lf 4094107697)) (node (lf 1071983720075411622) (lf 990900780410830918) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359091))) (node (node (node (lf 1812062219) (lf 7527055302971760164908) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 1044959917515800588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 792721505279934484) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 8117540278809540624454) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 8043618181331607306286) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1022424879364341808) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 855771900197453846) (lf 14698569875) (lf 14698569875)) (lf 3326231)) (node (node (lf 4093812749) (lf 8043699250522946633782) (lf 4093812749) (lf 4093812749)) (node (lf 103916399583387) (lf 6493947545257412608012) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376087631) (lf 828747000140202010) (lf 6376087631) (lf 6376087631)) (lf 3490125)) (node (node (lf 127005875298467) (lf 1144034165810479180) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505183301) (lf 7010456380421731205134) (lf 55530505183301) (lf 55530505183301)) (node (lf 811051) (lf 792724800190939174) (lf 811051) (lf 811051)) (lf 136351119876142))))) (node (node (node (node (node (lf 548871) (lf 136351522529332) (lf 548871) (lf 548871)) (node (lf 8486322024707362447494) (lf 139654889832524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 97926681115943860034904068) (lf 828750301896310798) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056429) (lf 6936804530807277813808) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 1116988376642601004) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 137998239514638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 891800697082265620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980582645) (lf 1044949469739335760) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 918829987132964910) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 1044959919931719728) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 990879889018814486) (lf 48933972254741) (lf 48933972254741)) (lf 3490077)) (node (node (lf 1279072875734843404) (lf 1135020368009478198) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 9224227824150619963546) (lf 792721504743063564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564335777) (lf 7969840201240773361690) (lf 14564335777) (lf 14564335777)) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 113258623828046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 139654889848910) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 792711606051405838) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693645) (lf 8117504237917893689392) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 7600896322462261133356) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 1130506870629826582) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 7010555462912068419604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1121530463204868280)) (node (node (lf 118209782145171) (lf 138555109523502) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 990895278759051324) (lf 105015777091763) (lf 105015777091763)) (node (lf 118761685926086) (lf 7231970436092025864214) (lf 118761685926086) (lf 118761685926086)) (lf 3391789)) (node (node (lf 1288081174635397134) (lf 1117004870256787514) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 139100906021037) (lf 792710506539778060) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 990876586725834778) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1630343) (lf 981902375571374166) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 1144034166481567830) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 8117459183229922230286) (lf 7047159881) (lf 7047159881)) (node (lf 7449731119) (lf 7674701321951836094524) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 8412679162496524402732) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 124806919094328) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858267791) (lf 846758100114833428) (lf 114912858267791) (lf 114912858267791)) (lf 140204511707326)) (node (node (lf 14563877015) (lf 1117004869854134324) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813353) (lf 1044959922884509788) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117012018962432152) (lf 8117540252421261557782) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3309881)) (node (node (lf 88255274378863047984037892) (lf 8486484160886587736122) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309487) (lf 8117459182130410602508) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 855787294031331388) (lf 1892455) (lf 1892455)) (lf 3260777))) (node (node (node (lf 1646725) (lf 138553901228134) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 139654621610086) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 8117243013746342936596) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 8117504245614475083838) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 1116991675311751214) (lf 14027202705) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 1022418281623388198) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432137) (lf 720660612841160726) (lf 14027432137) (lf 14027432137)) (lf 3195149)) (node (node (lf 119857170497674) (lf 1144034164199866420) (lf 119857170497674) (lf 119857170497674)) (node (lf 1116994424494424216) (lf 720658413146783756) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 51133398294605) (lf 6789194537325686030362) (lf 51133398294605) (lf 51133398294605)) (lf 3293509)) (node (node (lf 1368103) (lf 981896874993287244) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 5682272792713718054926) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 1044953871544025176) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 139650056749063) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 138552290213966) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 972865489972428814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056431) (lf 7231970450385677025328) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 7527082324569524437036) (lf 13624369291) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 1022413882368851988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 87970863104020) (lf 112713566560397) (lf 112713566560397)) (lf 16980549813)) (node (node (lf 5704687637) (lf 1144026467215704110) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 1022431476971077688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 6936768487716607623190) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3490079)) (node (node (lf 4228079639) (lf 8043744286519220420662) (lf 4228079639) (lf 4228079639)) (node (lf 4094124085) (lf 882793497290637324) (lf 4094124085) (lf 4094124085)) (node (lf 14765654176) (lf 8117423161029972967450) (lf 14765654176) (lf 14765654176)) (lf 3424597))) (node (node (node (lf 565253) (lf 138552290615374) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 136354072313940) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 828740403070435342) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676941) (lf 8560280138883256778800) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 1116994973712465964) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 137998776385558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 8560081965106489327636) (lf 1695823) (lf 1695823)) (lf 2072827)) (node (node (lf 963870386017198214) (lf 1116992775226048564) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091735) (lf 1044959920737026108) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211594469526) (lf 8117414151631694954518) (lf 118211594469526) (lf 118211594469526)) (lf 3408175)) (node (node (lf 2885984291) (lf 8043708259921224646714) (lf 2885984291) (lf 2885984291)) (node (lf 138551150198956) (lf 8117396131735627300876) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 990882088713158692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163))) (node (node (node (lf 598033) (lf 138552827502678) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 139654889914454) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 972855591146553358) (lf 15638012103) (lf 15638012103)) (node (lf 17114718415) (lf 8117450201319434911804) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 1144034163662995500) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 124808529707088) (lf 3691421747) (lf 3691421747)) (node (lf 1071971074416656526) (lf 8117450179329202356244) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3195139)) (node (node (lf 12416458905) (lf 1117005969365778484) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974313) (lf 6789041407241773760524) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608357357961242) (lf 828750302701617178) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473723)) (node (node (lf 99517413499043) (lf 8486529196882861523002) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015844192430) (lf 8117540246923703418892) (lf 105015844192430) (lf 105015844192430)) (node (lf 108203214782563297027211302) (lf 1044938478381236284) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457387))) (node (node (node (lf 1384601) (lf 17047683205) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 1022407284762116108) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 6789095454835348815892) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 891820484667686980) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 8043600166933097791534) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1022424878693253158) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 7674539171474529533974) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 981886983751221386) (lf 1144040761269731380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 7010438364923710062604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853197) (lf 7674638252865355120666) (lf 14832853197) (lf 14832853197)) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 8043744298613848326220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 7010438366023221690382) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425576) (lf 6789194542823244169252) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 783720902222528556)))) (node (node (node (node (lf 1138823) (lf 139650460065850) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 1117012568180473934) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 6493992582353198022670) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 8117414165925346115632) (lf 1859755) (lf 1859755))) (node (node (lf 5167489035) (lf 1116991675177533484) (lf 5167489035) (lf 5167489035)) (node (lf 105015240155307) (lf 1022431474555158548) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724033677) (lf 7010501419716539875348) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575)) (node (node (lf 810731505810817156) (lf 136351119474734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 882808887701962812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 7674638250666331865110) (lf 48934106488855) (lf 48934106488855)) (lf 3260709)) (node (node (lf 6375858203) (lf 1144034164334084150) (lf 6375858203) (lf 6375858203)) (node (lf 4094124085) (lf 87970326233100) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 882790195668746266) (lf 827491) (lf 827491)) (lf 3490135))) (node (node (node (lf 1613957) (lf 125353251864660) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 139653278367828) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 846754801579950094) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 8117414170323392626744) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723237347941498886) (lf 1144026467081486380) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 1130507970409906202) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 7969822183543728963604) (lf 52232104501263) (lf 52232104501263)) (lf 139104664395965)) (node (node (lf 3825410071) (lf 7600896326860307644468) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 1022435875822960708) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549287205854838808) (lf 7674701301061115166742) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3522863)) (node (node (lf 11476983971) (lf 1144027567532654650) (lf 11476983971) (lf 11476983971)) (node (lf 4228341807) (lf 8117414146134136815628) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644005) (lf 936845490254381104) (lf 134705812644005) (lf 134705812644005)) (lf 3424613))) (node (node (node (lf 79791760605869320014184452) (lf 136354072666202) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 139654621511770) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 6493929535256949604372) (lf 14564335817) (lf 14564335817)) (node (lf 7449944145) (lf 936852082894962748) (lf 7449944145) (lf 7449944145))) (node (node (lf 10805715087) (lf 1144039661221216300) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 127558583844968) (lf 12550840499) (lf 12550840499)) (node (lf 5436465229) (lf 891794096388620308) (lf 5436465229) (lf 5436465229)) (lf 3547567)) (node (node (lf 1269787) (lf 136351522127924) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 8117206980551277395980) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439131) (lf 936836693758705690) (lf 121510733439131) (lf 121510733439131)) (lf 3375425)) (node (node (lf 125905692598437) (lf 1144040761672384570) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796011694) (lf 720657313769357326) (lf 139650796011694) (lf 139650796011694)) (node (lf 1071984270166999238) (lf 990899680899203140) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3441009))) (node (node (node (lf 1138699) (lf 17047715975) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 1022420478901846028) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 8117261028144852451348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 8560280149878373056580) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 7600896323561772761134) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1022420481317765168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 792721505414152214) (lf 14430134467) (lf 14430134467)) (lf 3162391)) (node (node (lf 4093861901) (lf 8043618185729653817398) (lf 4093861901) (lf 4093861901)) (node (lf 105016045559979) (lf 8117243009348296425484) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553297944780) (lf 8560081968405024210970) (lf 138553297944780) (lf 138553297944780)) (lf 3391821)) (node (node (lf 127005875314855) (lf 1144031966787190860) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 720660612304289806) (lf 1613893) (lf 1613893)) (node (lf 1117020815994978472) (lf 7674692301558441803812) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 138550008913964)))) (node (node (node (node (lf 1597579) (lf 136353133142092) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 1117019165250338894) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 7010555459613533536270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 7674728336952530599984) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 819749695819005996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 1130488178931875862) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 6494001592850987663380) (lf 121509793800333) (lf 121509793800333)) (lf 136904835801273)) (node (node (lf 5838921751) (lf 8412697177994545545262) (lf 5838921751) (lf 5838921751)) (node (lf 31339772698647) (lf 936852083230507068) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 8560081966206000955414) (lf 119311441748167) (lf 119311441748167)) (lf 3211559)) (node (node (lf 6375858191) (lf 139654889652278) (lf 6375858191) (lf 6375858191)) (node (lf 499757) (lf 7010555458514021908492) (lf 499757) (lf 499757)) (node (lf 1876195) (lf 936833391197290522) (lf 1876195) (lf 1876195)) (lf 3277145))) (node (node (node (lf 581639) (lf 17046339589) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 16913465428) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 855762000834707470) (lf 5973286981) (lf 5973286981)) (node (lf 909391) (lf 7969876246530466807864) (lf 909391) (lf 909391))) (node (node (lf 927820697673220230) (lf 1144027566593130540) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 124805576917028) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929432590) (lf 7231970434992514236436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1139548161054572732)) (node (node (lf 5973155865) (lf 1135009372758818868) (lf 5973155865) (lf 5973155865)) (node (lf 855785096552431766) (lf 1044959921408114758) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384921) (lf 8117450180428713984022) (lf 14564384921) (lf 14564384921)) (lf 3359031)) (node (node (lf 55528357437477) (lf 138550948036666) (lf 55528357437477) (lf 55528357437477)) (node (lf 516143) (lf 8117423153333391573004) (lf 516143) (lf 516143)) (node (lf 9003074085041039229124) (lf 846777895753318456) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424615))) (node (node (node (lf 1646727) (lf 138553767010404) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 138555109965924) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 7231799298206673846292) (lf 5302231115) (lf 5302231115)) (node (lf 663601) (lf 990895278423507004) (lf 663601) (lf 663601))) (node (node (lf 11879456909) (lf 139654889570348) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1022431475628900388) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 8560226080294565445652) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227913)) (node (node (lf 6107389979) (lf 1144031965176578100) (lf 6107389979) (lf 6107389979)) (node (lf 1116994424628740264) (lf 720657313635139596) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1126020867820175514) (lf 1044923084815794202) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3178821)) (node (node (lf 8412490009117514285188) (lf 927853679062138956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499769) (lf 7010429358823966933006) (lf 499769) (lf 499769)) (node (lf 1908841) (lf 990906277968969808) (lf 1908841) (lf 1908841)) (lf 3424627))) (node (node (node (lf 9597722763) (lf 783720898799976492) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 1130488178395004942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140365) (lf 828750302298963988) (lf 51132727140365) (lf 51132727140365)) (node (lf 1126034062429536434) (lf 972886377472131142) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14161207443) (lf 8412553062806469427246) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1022425978875985968) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 882793497961725974) (lf 981902380672499858) (lf 981902380672499858)) (lf 3375389)) (node (node (lf 6241296397) (lf 1135019268497834038) (lf 6241296397) (lf 6241296397)) (node (lf 105015911276699) (lf 6789095450437302304780) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054863) (lf 8560117997202043240474) (lf 6376054863) (lf 6376054863)) (lf 3408207)) (node (node (lf 127005875364007) (lf 1144039663368699980) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042086981) (lf 7674539167076483022862) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 8560081975002093977638) (lf 614443) (lf 614443)) (lf 138550143131694))))) (node (node (node (node (node (lf 548883) (lf 138550545784884) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 963883575726997582) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 846764700405825550) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941707) (lf 828759094768107568) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 1135002775152082988) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 1044959917650018318) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 936836693356052500) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712114405) (lf 990910671586295896) (lf 16712114405) (lf 16712114405))) (node (node (lf 3556941843) (lf 7896125293534955274286) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025301) (lf 846777891659677752) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 87970997321750) (lf 51132995510293) (lf 51132995510293)) (lf 3522845)) (node (node (lf 10478164998019837231116) (lf 981884780365381686) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 9224218816401005428890) (lf 828750301762093068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14765719760) (lf 8117414153830718210074) (lf 14765719760) (lf 14765719760)) (lf 3211601))) (node (node (node (lf 106501) (lf 963883579015348302) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 136353803845716) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 8560081961807954444302) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 936845485825196080) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 8043618180232095678508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 1022421579084578838) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 7674638249566820237332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136904768684216)) (node (node (lf 819738705199775878) (lf 139654621151278) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957927) (lf 103360737558588) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761685926038) (lf 7305757412386998288406) (lf 118761685926038) (lf 118761685926038)) (lf 3440941)) (node (node (lf 10551960982613441822734) (lf 1135019268766269498) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 139100905971885) (lf 8560081960708442816524) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 8560280126788628873242) (lf 57731139018789) (lf 57731139018789)) (lf 3473755))) (node (node (node (lf 204807) (lf 136353803845637) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 1117018066275565654) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 7969930266636251168782) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 7969849227131725791292) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 1144031964639707180) (lf 1140973581) (lf 1140973581)) (node (lf 97318457376912) (lf 103364831240252) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071971074416656582) (lf 8560136008302017871892) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17114808510)) (node (node (lf 10805780629) (lf 1135019268363616308) (lf 10805780629) (lf 10805780629)) (node (lf 3825639465) (lf 5534662810227242549260) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 990874387702579222) (lf 1794139) (lf 1794139)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 1117012566838296634) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866551) (lf 8117504218126684389388) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 936852087324147772) (lf 57731273252903) (lf 57731273252903)) (lf 3309929))) (node (node (node (lf 1253521) (lf 139653412601861) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 139654890045542) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 675621314274443284) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 936853182406590526) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252850316) (lf 1135006073821233198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 846767996055027750) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 6493947550754970746902) (lf 14027432081) (lf 14027432081)) (lf 3244301)) (node (node (lf 119859250946194) (lf 1117018063993864244) (lf 119859250946194) (lf 119859250946194)) (node (lf 1531963) (lf 6493929530858903093260) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 6936768489915630878746) (lf 6241869909) (lf 6241869909)) (lf 3342661)) (node (node (lf 30239724216359) (lf 136353132740684) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277955) (lf 720658413281001486) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915945) (lf 120957017243740) (lf 136904835915945) (lf 136904835915945)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 138550680002614) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 139651801841742) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 990879888481943566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 7305757426680649449520) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 7600869300864496861228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 846758100450377748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 1044923084413141012) (lf 121509793849485) (lf 121509793849485)) (lf 16443547829)) (node (node (lf 83418980840614172431630340) (lf 1117005968963125294) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1044959920468590648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7010555464011580047382) (lf 1761367) (lf 1761367)) (lf 3522847)) (node (node (lf 6375563287) (lf 1135024766056054838) (lf 6375563287) (lf 6375563287)) (node (lf 4094124077) (lf 891800696545394700) (lf 4094124077) (lf 4094124077)) (node (lf 14497218720) (lf 855768597904474138) (lf 14497218720) (lf 14497218720)) (lf 3473749))) (node (node (node (lf 1155205) (lf 138552290631758) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 138553095569492) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 7010609502809062080526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676909) (lf 1044931877553291312) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154255887) (lf 1144016571476688940) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 87971265798170) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232238784583) (lf 6936804515414115024916) (lf 52232238784583) (lf 52232238784583)) (lf 2089211)) (node (node (lf 963870385950048390) (lf 1135007173735530548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 138001460740158) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 846759199626461206) (lf 1777753) (lf 1777753)) (lf 3440943)) (node (node (lf 11208532131) (lf 8486430117691059191866) (lf 11208532131) (lf 11208532131)) (node (lf 138551150149804) (lf 828739303558807564) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076771388835266596) (lf 828759099197292592) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3514795))) (node (node (node (lf 335897) (lf 139652339130454) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 1117018066544001114) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 990869989656068110) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 882808887366418492) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 8486529189186280128556) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 124809066578008) (lf 3959857203) (lf 3959857203)) (node (lf 1071971074416623758) (lf 8560172037099036901396) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293443)) (node (node (lf 14563942553) (lf 1135020367875260468) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974297) (lf 6936615359831718608908) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608357357895706) (lf 846764701211131930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506491)) (node (node (lf 125905692565667) (lf 1117018064396517434) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019321196298414) (lf 990868890144440332) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 131407277777095) (lf 990896382364319806) (lf 131407277777095) (lf 131407277777095)) (lf 3506539))) (node (node (node (lf 1646745) (lf 17047715845) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 1022413881831981068) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 6936669407425293664276) (lf 13893197963) (lf 13893197963)) (node (lf 2007251) (lf 936856480941473860) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1135007173332877358) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 1022431475763118118) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 8117261029244364079126) (lf 6107603027) (lf 6107603027)) (lf 3277077)) (node (node (lf 1812111373) (lf 138555109572660) (lf 1812111373) (lf 1812111373)) (node (lf 94905178115550791936065562) (lf 7231799293808627335180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353243) (lf 7969786158045244817434) (lf 16980353243) (lf 16980353243)) (lf 3293511)) (node (node (lf 88859811120682653817520134) (lf 8486466156383682871372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 7674521152677973508110) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 6936768495413189017636) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 94563637493767)))) (node (node (node (node (lf 1204359) (lf 112159112200268) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 1135026966689955918) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 7674584203072756809742) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056395) (lf 846773493277622320) (lf 2056395) (lf 2056395))) (node (node (lf 3020038157) (lf 1135006073687015468) (lf 3020038157) (lf 3020038157)) (node (lf 97318524510351) (lf 1022435872601735188) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 7674584206371291693076) (lf 121510062301325) (lf 121510062301325)) (lf 136905641238745)) (node (node (lf 98966046916740) (lf 138550142730286) (lf 98966046916740) (lf 98966046916740)) (node (lf 1499191) (lf 1022424880169648188) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 7969786155846221561878) (lf 52232641372183) (lf 52232641372183)) (lf 3309861)) (node (node (lf 4228046863) (lf 1144039661892304950) (lf 4228046863) (lf 4228046863)) (node (lf 4094124077) (lf 1044923083876270092) (lf 4094124077) (lf 4094124077)) (node (lf 843875) (lf 8117459189826991996954) (lf 843875) (lf 843875)) (lf 3178841))) (node (node (node (lf 122887) (lf 126450682986501) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 136354877718612) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 7305766415188206534670) (lf 5973286983) (lf 5973286983)) (node (lf 1135037413527748780) (lf 846777891324133432) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113811198713999) (lf 927836086876094508) (lf 113811198713999) (lf 113811198713999)) (node (lf 401455) (lf 1130524463084568602) (lf 401455) (lf 401455)) (node (lf 100949364644900102929465414) (lf 8117396136133673811988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127525053)) (node (node (lf 5972893719) (lf 8043618184630142189620) (lf 5972893719) (lf 5972893719)) (node (lf 855785096552530086) (lf 124807723860036) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1549287205720621080) (lf 8117423158830949711894) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3375413)) (node (node (lf 8338730055520019054755) (lf 981886979388637242) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516155) (lf 846753702068322316) (lf 516155) (lf 516155)) (node (lf 128108474179749) (lf 990888685782925360) (lf 128108474179749) (lf 128108474179749)) (lf 3457381))) (node (node (node (lf 1187975) (lf 139652607549530) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 139654889947226) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 6789077440436839301140) (lf 15638077641) (lf 15638077641)) (node (lf 860241) (lf 8560226102284798001212) (lf 860241) (lf 860241))) (node (node (lf 11879456911) (lf 1144040760732860460) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 1022413883442593828) (lf 12148170915) (lf 12148170915)) (node (lf 5436465225) (lf 7969930269934786052116) (lf 5436465225) (lf 5436465225)) (lf 3383707)) (node (node (lf 483355) (lf 139650057011252) (lf 483355) (lf 483355)) (node (lf 136901614280873) (lf 639588119208902668) (lf 136901614280873) (lf 136901614280873)) (node (lf 121510733373595) (lf 972865490777735194) (lf 121510733373595) (lf 121510733373595)) (lf 3440961)) (node (node (lf 125906229469349) (lf 138555109621818) (lf 125906229469349) (lf 125906229469349)) (node (lf 516153) (lf 6493920524759159963662) (lf 516153) (lf 516153)) (node (lf 1071984270166999206) (lf 107762877710404) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457393))) (node (node (node (lf 1006739467) (lf 6641611587432091074604) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 1022424876948422668) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 693635712783958036) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 8117504250012521594950) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 837765193840148526) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 1130506872374657072) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 828750302433181718) (lf 14430134419) (lf 14430134419)) (lf 3211543)) (node (node (lf 6241345549) (lf 1144016572147777590) (lf 6241345549) (lf 6241345549)) (node (lf 105016045559963) (lf 675616916227932172) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 7674674281662374150170) (lf 52232909938767) (lf 52232909938767)) (lf 3440973)) (node (node (lf 100617059360931) (lf 1117012568046256204) (lf 100617059360931) (lf 100617059360931)) (node (lf 55530505150531) (lf 6493947546356924235790) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 846766896207855652) (lf 892971) (lf 892971)) (lf 139649520541740)))) (node (node (node (node (lf 1335443) (lf 138552156397644) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1135033563759820878) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 7674638246268285353998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893029) (lf 8117450194722365145136) (lf 893029) (lf 893029))) (node (node (lf 112711552835723) (lf 8043600165833586163756) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 124805308399638) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 7674593213570546450452) (lf 130306960629901) (lf 130306960629901)) (lf 136905574121688)) (node (node (lf 84023517546404981246148614) (lf 1117012566032990254) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 1022431477239513148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 6936804516513626652694) (lf 119311441748119) (lf 119311441748119)) (lf 3309863)) (node (node (lf 1288063580033433614) (lf 7896125300132025040954) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 4094074925) (lf 7231916387398939181068) (lf 4094074925) (lf 4094074925)) (node (lf 1892579) (lf 8560226083593100328986) (lf 1892579) (lf 1892579)) (lf 3342681))) (node (node (node (lf 1171591) (lf 17046741076) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 17047683156) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 7305793436785970806798) (lf 7047028805) (lf 7047028805)) (node (lf 909359) (lf 8117450199120411656248) (lf 909359) (lf 909359))) (node (node (lf 7600842263877932630150) (lf 981879282807242796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 124805711134758) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644899552838074382) (lf 7674692292762348781588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1139548160517701820)) (node (node (lf 10268893333) (lf 1144016572013559860) (lf 10268893333) (lf 10268893333)) (node (lf 855784546461073558) (lf 1022435876628267088) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043033) (lf 8117459187627968741398) (lf 136903762043033) (lf 136903762043033)) (lf 3408183)) (node (node (lf 55528894308389) (lf 139650459664442) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148527) (lf 855760901323079692) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 855785095008075832) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457383))) (node (node (node (lf 1187973) (lf 139653278638180) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 139654621593700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 7305586274501646270484) (lf 6107537483) (lf 6107537483)) (node (lf 13577299093589848621104) (lf 8117450202418946539582) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14026940557) (lf 6862999539014284247086) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1022435873675477028) (lf 12282388627) (lf 12282388627)) (node (lf 14027448525) (lf 8117540251321749930004) (lf 14027448525) (lf 14027448525)) (lf 3260681)) (node (node (lf 120409073868947) (lf 8486484157588052852788) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424628740248) (lf 6789068428839538032652) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224362949183415074970) (lf 8117306067439661121562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 7896134317226884448332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499761) (lf 7674512145478718750734) (lf 499761) (lf 499761)) (node (lf 7047274597) (lf 114359947477072) (lf 7047274597) (lf 7047274597)) (lf 3539315))) (node (node (node (lf 10403029131) (lf 7895990184446622285868) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 846754801915494414) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 846764700808478740) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852564565) (lf 972891875030270032) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013756563) (lf 1116994973846683694) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 1022431476434206768) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 891800697216483350) (lf 46734814781461) (lf 46734814781461)) (lf 3391773)) (node (node (lf 6241624085) (lf 1144026467752575030) (lf 6241624085) (lf 6241624085)) (node (lf 105015911211163) (lf 6936669403027247153164) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832836817) (lf 7010609509406131847194) (lf 14832836817) (lf 14832836817)) (lf 3440975)) (node (node (lf 6715398561535624495238) (lf 1144040762880344140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926090784102505085681668) (lf 8117261024846317568014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 7674692302657953431590) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 139649654759470))))))
set_option maxRecDepth 524288 in
private def p26886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30f473384b11cc53e060208043067d3dfe5fa8b4902de2f527bec56b07fa1d1a7bdcc0117c605bc5ab4f799ab234140c58c0e999b005400b8164978315ac2b48a2e8e8f33346c9816f17811b5e36b87469eef19bc28f86a28e531f643944f759a9631ec0b78b849e0708e478147818fb21e027b9cb8902de353a7b8cc6917aa064c6464f6f8a3a19f27b5c1c11ed53d963448f649edb08dc1c78f029ed71a042ca8627056608d41cc85ad04b63da63da87e30e4d3d9e398874c9d2f3a5c3354f65806200cc1698f649e17190c34981eb1e160a4a7b2c35106210a5e14b829f07113d8e02f8063057d1ede3ec87b68dbb1f8436e80549e9301547a481c29ec3050c0394f5f853208027aecf511e9e1a8a3cbc7970deb1f9437a4f5b8a8601ca7a7c14d1e9d1bb63f386ec9eb310f429b4f57828a049a7aac42b09a13d4e349899c925f0b3c168892e8e831f8c3a0489787360e7444b47dd8fc61f7433546e58fce1b927a8c14f1e9f03840394f4d88aa1a7a7a5c0e300e53d2638986da8e7f1d2439f479b8a6e1b7e02a86df0f391e263cd87e10f11218642f886100e53d1e06c807282d30544039416782d200640b34f45867e0cdc07c814302511d463a8875b0f551b1635786470d891e4e3f187928f071ebc3c14f2b8c0a3caa758c6ab02b615a47584f438eb61d427a0c7430f7f1f643df4f058bfe3c143a64f038d560ecc7814eaf8d560edc0ae8f3f06d617f47574f3f876e3a42791c6b31e453cf678a861c9e0f165c7834f3b83fa0aaa79ac0d701793cce20b85c89e470e0433886ba9d4b17b411583649d43118c250489588a601ca3d0c6df00a91d163d687448ee71dcc4b746d78dae1c8a3b9cea512c23c8c79a85630ae63ccc4a289550f42117c36b87730f623cec75689670c4a0ff4242809b112a090c3198ea09e773c8c75289611e6a3ccc3d086d70ee61c8c4aa8573128a117c2b1838b074a1ad435b8895013618a424283f507fa259c2ce85c303720ae41304f359d4a258479a83a512aa159c79d47cd8f9a17fa79dcf23112a1acc15c8e2b12e20b0432786c29e6b1acc35f8f2b8c021b0c4b84ea59e6a3c8c3598ea508ce155c4a28f3b06ee3cac734856b12a93cee7528f350aae181c35986bf12dd3a9679a86b31d4a0ddc4b78f398ade1af433785589d4b1acc795896f12aa3c8c359856f1cd215642b5866f1d4a251279acf3512dd3c6e359867b05c20b8c78d85609e6f13e40124f2b877a25c479588e49e6b3c8c35988050ade15742ad860708e6119c33789450d8225541d28895015215ac04d8bce9e671aa42b9894512aa117c7864f318d660f247954f2f8fd61e82753c6b302c211cc75386b3049e05841c34f2d884a3a2a795c64f0d910b1607c812e85830b1403482c09e473c8c795895912e219342be894c9e571acc795896109e63c8c30785590ade25ba791cf2312e13cae4b886b30af6253432686c29e5311bc23580248b9b165c2e64f278b3e192421285da9e4b118c7874f238d661b0a1e5c3cb0d893c86111821d0b7d1f2e36b87cb0bfd1ea63bd87af0e551b4e36987a89e3f1fa43d14f1d811a057c78dc47100493c66234846500493c5e010816487e302341f8810100493c562d085a300491de63ec87789d3b15cc74e4f138c46135422e8f118136120a787c6351dad3c3627785650a951cd62ce862f1dad1b5636a87349e17172c39787bd8fc61ef2784c235056a0a3a783c4170b993c163ec87cc9e070b441b44f018a96120c3d087eb0ee53bfe0a883649c5f197432b8e2e8e631f643984efd8186030400c806702513bee0ff864b04053be602181ff0c963ada36fc7d30dbd3bde16f867d01fa0ce277ac3e708513bce02185d1053a0802778c033043a06bc0ef4315865a0d6a185c30b0ce20c52051c02f04e2028a777c4f30ab503d607b80f50cf93bb616a83809dd70b4c19c4ee980621a2408c4ee78892130c2744ee5806205240394ee38d1e0c3a770c1af03b93b7e187830b0d121a3c11485f09dbb01141f68463084d3b6e021823f0482080276cc4470892128276bc6b30486187276ac4630c393b2e11f8eca9da7010c1108072822303cc0884ed1879a193c1e84ecf847e18d4233861c9d9b05340d44ecb8c960aaa764c045089a01ca763c3610bc6077a6f0c6590cba3782762c27105913b0e1b1835b0d120c4a760c0f30606044275fceb9014a18d413e4ebd86ee058a75dc0db03513ae601780a28e271f9c3894eb7843a010c0d782028ed31f943b44eb589ca01ca759c3c30166068a758c36f1d5f19a42a8425f83820e7c12f4ead8d5a18ac34586ba9d57115c0394e978fba1f8c3a5477781e2045a368c6b11d2d097e2b583fd0cfe026c2ca85af0f6a1b44393877704be17f424247cf8ef617fc36987ce9d531fac3a34ea78cf61582746ce8d0ac1097e314825e9d4b18c435c4ea385aa0c4a750c59507fa19fc24285af012206e414145bd8b3a16f274fc6b108ce157a74ec6310d7d324e1cf81c1021a324a74dc4510d3d068608e81a09d331ac42798e9788da156274ac6b11d291d263f4874884bf026c12f4e9588da0d7e279856086bb0d7c036835c9d270f9c2238687081d3a46354815d06d93a3e1ce809b03093a3627c84fb00493a2e2cf864b03fa176a744c3ed085d17b6033806d059117ae2f580710bd9) (q (ReplayFast.packedGroup 6 0xa42810c61b0501407e23080b30c8a12ea80ec2d106d5406e0a2812c8e771c3c3d5466b8e7619aa80cc22104093cf60b0815f06fe3cf280bc14d06c540560ab836aa0270b54187501186ee059a807c141024d40360ec862f0b85402e316840ea0130b3c1b75007871e08dc1b650058ca21872801c37707a1400612183809fff0b5433e4ffd870e09241ea4eed84863bb27fdc0811d713fe60a680729f03119c7c04ff78ad2153a7fac4df0ada16327f9c70503093fc621284c69fdf0fac2054fed8c8e3eca2ecc5e30baa1764300864b1e4207fc0d785be9fd70f9c2134fe98ae63f327f3c5410bca1a7a7f2cecd0d4d3f8e1ff875300a93f86315868b0d713f7e225844d0d3d3f7604280ba9fb71a147a284590d453f660a181269e133c2401084288f8308bc2f74795845e17ca3c1c22b06b5146e23084f10f761f0478f87830f2a154c25f818b0a353f5e0a481149fab09241c04fd3810a030a7e8c56f1d311e4e31287929f9f1a241874efd823e1bd4367453f80da14fc3538efd0d453f3631886b89f97021479a4fc9810a02f27e3c6070d713f1607c81629f87137c23184c69f83193c3644fbf8c9e3eca7dec5ab0a121e443dc4fbb8c6215c435c4fb988da15bc2ac4fb781b203023c0c7810f4d3e5e31886ba9f0315b42ac4f5f8c1e3eca7aac78109753d3e11281e29e8b1a143504f39845a17ba799c4ef08c2152a786c78d0f493c2e07c81269e1314ac29284f7024d3c0627985589dfb1a1c2f7479387fa16aa1b8c23906e114663bf87930a313b1e06b80c08993183c2644ec587ce10aa760c64d1f653afe36586ce8f9b117c3e64ebd8d523c02758c2271d8d3a362ce8f968fd700547aa47e988be3ac23f3cf811e891f963588e8c8fc700bc75f47e18b2e3c2a3efc6911e651f6e3588f3887971abc1e542978d660a5a3ecc0431ebd1f5e1158f4e862b050c18a47d38c7e3c223e8c0411df91f363548f0c8f93052476047c580fe3af23d9c0dd1d890db6355836c8b5716542d545c98b2e17220e2c02b0389071e01581c6838700ac0e14401805a10021ffc02d07fd100e0168402813b009c04e411f8072047a087c029021d02d601b80b483db00ec0f641ef807607ba0f8c03b03e110160168404839300ac0e4441b807a106a20ec03d0839106601e8418883f00f420f45cb8b2e172a392c7e90e491bfe3f486fe8eeb1fa43ba47af8fd21eca370c7eb0dc11cf63f5873c8ec71f4c3b147158fa61c523b6c7d30f891d863e9876c8eb71f843b0473b8eb61cea387c75b0e1d1c1e3ad87068f2b1ebc3ca47918f5e1e423bdc7af0ef51c363d7870c8e0b1ebc38247c78fb21f323dac7d90fad1ce63f187388f1b1f8c3c647678fc61ed23a9c7530ecd1eb63a987c88f3f1d4c3cf47718ea61dc23afc7ad0f8d1c7e3d6871e8e2f1eb438b46cd8fce1b3238dc7e70ebd1b2e3f286ca8dc71f9438d466b8fbe19aa370c7db0cd517fe3e885fe80ab1b8c02a46db8dc2015236cc6db00a91b3e36c805480171b3c00546cd8d9a002a7dac3fd0c4a19fc2428091050606e42d747a38fd21e8c2a943698d560da21b8c6ab06e10dae355836a86df1aac1b7454f8d52153a2a9c6a90aa5152e354854a8a9b1aa42a645518d5215422d6c5950b5916be2ca85ae84bf18a412f4089807e02227abc0411ead3cd601f8f349de7087c7794ef9843a3be277dc0431df5028e06e80a29e4316747904ef5808a3bd2162c04105893a763568e9c86bf1ac41af4eef8d623bba776c6b31dd93b8610e8ee0822300c408841ff808607fa100c0430401080e0218202840f010c103442b808a10aa217c045085d10a60228428884f0114213442d808a10b2744c0451d111b1e35786c68d931abc3644205808608120eec03303b91576358855c8ab71ac42ad43898d660e222b0c6b10ac1156635885588abf1ac42af46bd8d5a1af2054c02f0151029601780a4836f168c0db43f38b420fca08bc031022d044e0188112817f00fc05f40c3807e030a2edc59f0bb51dde018877682530104094412b808204aa097c041025d04b6020812c818300fc06040bb807e02ea05ec03f0179029e01780a6815700bc055411580620452093c041024d046601881188b7f16742df45d98b3e17622ebc59f0bad17562cf85d483b700cc0ed41e38066078a0efc03303bd078601981e0881b00d4206440b806a102a208c0350821103e01a840e882700d420943818d660e021c1c6b307050e163598384870f1acc1c345c18b3a17022e1c59d0b851b0635686c08d7f1ab435f46bb8d5a1aea35cc6ad0d71130601f84c09d2700d474946c38c0a180436146cb8d96002a7d9c6af0d85342e08e81eb1a15221e15b82b9110d3ec615b89249f5f10ac2d083ef0cf93eb65b28c5102de33927d5c615049e09347d4c67d1f4f13d427b80249f4b37e4702831d1a193e8e6de83e11b61130606c84c101113e86336869e8113022405e4f9f84920f141564f9d8d0e16742df86a1044e3e1a7cdc6270382096a7c7cf8f1f3301142954f978b4618540ef827e9f2b149c7c9c66f0d453e466ea85a71b593d5600e846f1ea93e3e295852707de10a27c6c5911eb715047ad49f9978227a42b389f89f1705140a186a29f1319c47c3c69f0d4205441ad4f858a86163a7c1cb8b190205f46e74cd599b62f8c2588cd49cc7) (ReplayFast.packedGroup 6 0x29e456f847b05da25224acc1670c163ecc8cf859d0b42104433686a3144e2a644ac8a3f148e2a260a081a8948f2a242828aaa944f017c8b749598cda1a8c33b811b0a4e144c2ce85a10822289c5238959232627c254ccb3715322ae42828a2d02b626ea8cfc1470231465e1b581830e0a1d3a51bca330bbe28da586cab10cda18cc35c85810b061a8c586919f0cae2c3a8cac0f3022d45e606387a09563465c8ca83a5074e16742d185a10cda18cc35c8fe90d4215bc20891790232045c03680f303be167455e8acb1562169c4e7815b149d45e62ce85a1082245dc1358abd159645e42d38966a32f2b548cad18f1fb6114c22c806f074e465c08c8a8b22f246544aa51a58b3a167c11785f100de0d928d1c59d0b4645f28d0cea90e6d467e2ce859f0bd5467600c80a4a3371d8c37c519986de17f42a851978b3a168c11481de9f7b18941fe8fbca32b2b2c2828acea32704341fe8a92a32316742d0840e9d1b017c03480df01ca3a328c7c59d0b3e1f0479c9176a31b043451f4a9f863a2a7a8c5c149023146262ce859f146a177c51d51878b3a167c02e805b0bdd46165a1865d160946060a88073045646028c1cef105514606113827ea2ff0a7c1634f4d8cda115c7a64fdf8cda3f7a8bec22703bd45ee2ce859f0f8145e65628abd05da2a2a8bbcac507c22b0a8bac22f06b545ce2ce859f22e301bc03685eea2df01a407080db1d191e5e1ad83170f2e047a8b6c6df0a6145ae3008609055945a621b83e50a0a10748b3c5330ec21e728b2c62f0b79458e1f3840ea2c311b426645238a4619f28afc221040545762e9869ea2b706bc0ed515985c209341c051578b8608a42de51558c6a0a0a8a9c0dd01ca12928a8cc111a0e065c6e8514f81aa3f7279bc61b049a3cdc2ac514d88ce15b42ae4f1b8cf63c6a8a5c61b049a093c3f2514989e2154a894c3fd2251451e11381e2a28b1a1482a503f874640fa3efc5970fbd450e0a08128a2830b3434a86e0a27f1094822913b0a5a176c7ab8223003e07fa78dc56108e63c6a89ec4f30a4944ee2128524a27318bc140513785b203d418951358572096a899c2db070144c63e58722a25f14ec351512d88f6197a895c7b70f4d44a62d584810ef71dec3dc4e9b8826114c74d51278452078a892c4530825448e2f186a4a2431abc88fc2d30cf944760d781fe9d43137c750511b85aa3a8c1868149022544662ef85aaa22f0d447755115a22605140948f570a3e0cc4888511381f603f488850cda19a102a888c6970cf9048600f80190242425a887c0f521e5443621584271dba41da885c12b221303f407d867ca20f01f40698eb9014a429c05d910588c6194486f51038c960aa2880c0d50351430e0a290c2a1ff141487ec0eb021d43ee300860f094943e62ed85ee895712ac30384a2a1ef127c247861ca1eb0b841268386a1e7051c0894ed5881e102c3168ed4a1e3009c06786cea1df182430d84a6a1db053406a8894a1d70c0c08a50e9837e100a267c68f0b850ffe28283e507fd132626484cea0cb01b483250e7858e08ac11686a6a1cb08ac16350e3889a10b2870c6010c1e129a86fc635206910e621c86dca1bb01c416350db85a60cda86cc64b03fa175a24cc6330d1a1b02245c48b0932187286bc215005600e409a87a0a1ab08bc22c869d0be9434e09d80eb0a2a047a868c4c5017d433e24a80df003a0292866c4df084d432e07f867ca19306cc0ef43098452007c07a8309218f16d40ef50c5a15633ea861c521025143062e985eea17f03cc08950bd865219f285dc5b7081d42e603f80a4a16f16cc74985f4a16b022c0b250b3838e07bc3718710a1630c740d581eea15f0f9c76285e3081d42b603384e8a157066460440b580ee02d26dfcdbf07c236ca854c5b3081d429e03e80d3017942962368560a14708940ef50a1844e077284fc2cd06860bc244ac0351129001e3d080550df21dc408f8007083142762798526a13705241808364a1330cac15283d48e2f1c5c36d50979f4e149a84ac67b0a4d424e11c82909d8b111c76250918356070a847c26d03b94236121908920a941263599048a117052c08c438584860e12844c671070d421e04d8188a0c70b6c831508585c60e1a841ccfb16da420606d80aaa0ff0504096507d81aa030283dc64920f307ec2ed50778c92187283ac07f02c91cf639e8736a0e702140b2506f873641ba838c68d07460b5435d8609070d41be39c906d8d060d0c166810d05e50c861dd8320a0d70b6c19c504d85b60f1c826904ea06318948185069859e419e1c6836aa0cb019c1635063878a09241c4506188be121282fc10d0a191e5e3cb8532a0bb3cbc37e505b8202416627e801d02c90c8608e86950641415e342869ea0ab18cc1d286baa0a703e4094432186860b341905051877a08d48114fcf86a23f3a79fc2391e7d413e1e386c8a09b18441c4504b8c661aea824c2db0cf940ee344903aa08f019c08950458c9210942ea504388b217d2820c1c10d0216b27e7c2d31f9d40fe34686ba8797193c1e5503d8d0a1a8a81dc3510d4540e611f82aca06f1a3c33e5035847e1872819c4ef0a9940c61fe85aea05f191c2ed502d86f219f2815c6d50bfd3eae7d58386a053137c2318ff18c923fc2813c68f0b791f8605987e0a04b04fc0934f419e820c7a811c0b30c8a))) (q (q (ReplayFast.packedGroup 6 0x2bdc07a853703b6077c8b2862f047e111c8fa82810142475a29bcca3041217a400f87971c3208446fc81ff042e37bc8fc83ff1a1a008457a8af705ce0be427b81011ace14dc709844b241114de1ff8d0d00a6013c90884471c1a141487f86f30f3e14da908c3ff1a1a08240109209a3ae109c05b8eb18316306a3cbd1f9226e17a41ff8d0d00a6013c104800f003e008457a8af7089a1a6434e91a701ea384c6fc8ca3041637bc85d8e0d0a0a482475882e721fe1bcc3cf87970a6548261ff8019002e003c00f8021212e10aa8d3c5d3040544de2f48209202e36c23cbc3ff23f634323cac1ff1bf11d860a883628bd3006400b800f003e008457a8af705be17a46f7820b042e37e470c87610ba6113477f8fa70cfa1a643ca47618bd237bc1058df90656382c10b8e1905be0ffc6868053009e08240748af515ee383c3b0835506a21a6434e80f51c26328c28a87970a0a482470647619c1e17a46f782171c320b7c18b83ff1a1a014c027820901d2006400b800f003e008457a8af7226e054422c92030a1e3e9c08f867d0df242a43b08e0d07ca10742e285f1206e476a89bce0f1c2603a41ff8d0d062e013c28a811f0dee1c6c37685e91bde082c6fc832b1c16085c70c82df226e482470683e5234e43a6029804f21fe1414874520987fe34340108af515ee114c20785b3241219f289bc5e91bde085c70c83ff1a1a013c0108af515ee0b9c89b868f060e328c87f920f9c1a4836229840ea41742ec70651a7a316328a77fc44d085517a657b8af505be17a4905867d003e082417c81df0d0e0c5c1ff8d0d009e03a477f8e1323fa007c10481df0b76383437d879f07fe3434029804f234e328c2828e170a2614c2905ce19042237e41958e0b07fe3434904c101031a359a8b2c1db22ca077a903c16f1736481606d9201893a02922f4d2010bd1480e0a8869d2405480657a8af70612328c18b802105ce0be41a8834f09ee42ec70692011c26480e22c8544a4030ffc686804f01d243fc37586f523fb047c8fdc5131c2d17a657a8af70612328c16f8209003e077c2da85b70cfa383427b85e923f305346d845e987fe3434029804f041203a401083650bc61a742f48e130856141470785150f2d0ffe1048af515ee47ec1ff8e05065e37e4108820b1c3247dc6f743ff87fe2bd457b820f042a086c6fc8def23f238628fdc20923fa38140a191fb06b547fe06d80a4a3fb086c70c8209003e083c6fc82030ba6383c01082151bde2bd457b9109236a42ec70683e505ce17140788ca300a6013c07491fd1c26141408786eb0ed210742888e16a3fb08546f7821b1c322bd457b8209041e37e488491b50d1216d482151f9a36a44221ffc0f123f603ec187868f23f2386434482e7194608241ff85f4a3f747e470c820915ea2bdc8fd832f1bf247dc1058deea3f7050c8fc8e1901e203ec1048af515ee47dc76151f981fa2bd457b8217043637bc17c8e048ec702f460d43ff80a6013c074801900d6113422b845908a6383c7088e131c1a141408786ef0ec60ffc23b847b014a2e6a8fbc0fd003e442417c90c6a06f0b4c81b51f587ce111c20551f3886a10628f8c22f00e547be110835aa3db066460d51eba21204a2198c3310cf947a68838c1aa3cf01f406980a4a3cb125405251e38a2e10628f0c0f10251477e192867ca3bb08a476451db845e0d928ecc07f0fc546c607991b0887300f421c51d7801e005c03951d5801a005403951cba396044a8e9c0f502250be618282f90cf947460338069064a0bdc1ad51cf87d210328e6c11523973ba407a4fe3807a0f947f151c98bda08fc83251c785f2077a8e2c3070cf9470e2718f5aa38319242eb40818102020c30e50bb88a642ea8adc21d22b546fe0348071014e0074205409d80ee11ec04e51bd828a414a8ddc0d31d7146e601780db00e52cf62648463098e43843288b3c89330e9c24c51b7886201ac3ae83ff08ee0292130c2550139096612c85f704c146d62da8ef0a36703e47ab51b18296044a8d7c201235b006c05d51ab845e089c2df40038ec21e8400184189d57039475551a9805a10f43d051a7860e462a8d2c68d0d16077a4acc6330cda256435d519384fa0a0c06e80a4a3031ebc3dd517f87fa2ce28b7c35123453d3606b82c7053e0a6c19b4f4981a62cf603e80ba966f00cc01782828e2f04fc078811283931c5c0e44b0d805a00ac56d4adf83563d22567c029005a2a4a565c0d722fd2af619590389517005402b80a4944f01f405f495992b22a2c0a88a27074e182c30986150b3a167c2d0866d0c661ae47f4857f08223ecc56791a514f22a641b2805b00c64604052807d099a10a45668acb157a2b42567c69d15aa195c5664abd8cae461459e8271095e29ec23d89e295732a6c32b8a949517289c4ac8a8b0cda1a7c2ce859f0b1e3d343e04ab18f8e1d341b74aab8ef2120a36fc43d0dbe3d62545c3a712b2462c2ce85a10cda3fa42088a272346469455e8acf15aa2b2c54585a70a0a28ca54cc06900ce0d9253cc06f00e20d92513c633074e289c7668958948f144450349598cda18cc55889590b021ae24acca470c6619b45588a79167e0e941d386b91fd215bc4ac4a798b061ae2523cb0d15620e941d3860b0b3a168433686330d723fa42b78411233e3ecc4ac8a97166a0f84580827104d6) (ReplayFast.packedGroup 6 0x38440628133007200a402984410f35002665181e906120ffc68686dd173605f470a8133007237bc014805301d2007c0a7814d1c263814176810f0dde1bc438a8745012e070c84880091bf20a1470791a7062e0d2a142c4370a6d025e02980970f4211042c18e1084f709ec30482848dbb04cc6f7805301d2006400b801f2372036c75c814f029a1f8c1288e131c0a08fc176810f0dd61bbc37a8715212237e40ff8edb062e174c8698e0e87ff005c07c8d6702de36c45cd814123710c260358431089a115c22c84531c1e38447098e0d027603dc1848d0c81ef116470984531c1a113470783e508ae3844218806b0032145407b876923e612b42588762861300a4029801915ea2bdc07c8d6702de2e6c88380a5183611dc37641e9994600a40298019002e2bd457b81e91a1a03e46b383091b6205041ff86dd02de05cc5cd8e152372036c88380a5092e481c2268c1b08ee38447068e0f0ddb032c7f146dd804242ec70685050a0e384c2f4c5811c290ffe57a8af7027247dc7024345a3d22e6a184c1e91a1a008421883ff1c1e0c24706843d0876384c70881450a42475c271842683d307a4707844d061238341a2843d0876384c7088db10b8b053c07191d6868b07a470783091c1a11346518133007200a40298017003e17142f48067018a1b7437383451b6246e407180d51736384460d809d04a2076c0ee82d91dc50d1600c8017001e007c57a8af70d3a0d1490183171f4e0be41b045e9801e17a476445c583d2383c1848e0d089a328c00f8e130dda16942e281db0dee16c42d28505089a04cc01c802900a600640108af515ee3ac4202871b0f321b6476f8267014a443428785329dbf2e6c14080cf018e08fc70890d118353ac6226803900a6006423b80a5173611ec70884e9098a385c60d8513018e45b237bc505026600e40148053002e031402a8753080a36c403391b901c62e6c23d8e108b8b1bb42da8ca303d2383c1848e0d026600e40148053001e0b9c16c90ff061e1bbc2e287a08ddb07a470783091c1a113465181330072046c014805301d2007c0ef82e705b243fc37586ef0dea1e843768edf0ba63e948fe46ed801e171606291f91d9107a6651802107fe07a4709920b060b145409980390052014c00c801f07ca141429b90ff05ce077c2d284030eba1c6c3b483050db114de28a803900a6006437586ef0ed21e84182c419018a12b4058876283d30ffc0f48ca3003e2bd457b8459061238342e2853703be0b64182830f0d1217d22e2c017001e03142f480728a6f16941f28317026600e408d802900a6007c36780550ed21d4c20084770a6e171410191c51f49171622c85c50bc6107428785448a6f116418b811b00ce05447028fa50636080c0ff8e0b0b8a0a9420d8c1b095a12c42748e1087ff10cc1848e0c83d3328c099802903d2384c1ff85171c2d0ffe1a284590072014c0748017001e047c37c87a1018a01cc0a78fa2868b116401c805301d205448eb9203018a143c77e430585b2006400b800f003e480c1828fa88613008485d41e9803e008490590d30dee1bb4099913721fe169417381de81ef04cc01c80530032115c2298e111c1a43c48db8b9a80a7007c104805307fe343407b8e05042a086c6f78e1903d2113422c84531c1e384c7068309194643a4173834503be169489b430981ee381410d8e19042a37bc57a8af7061107a607b8e050436386410a8def15ea2bdc18480f71c0a086c70c82151bde083c6fc8209003e008457a8af7194642ec706853703be431c2d281e90406080416f90971d6244442f94eb181ee38141078df907fe343457a8af702023bdc6b382a51d61425e10480f71c0a083c6fc801f04060c5c10d8e1907fe34340298019002e003c0108e13226e383c84b8efea26f14141f290d32336100a0f4c02101ee381410a8def0436386485d8e0d1946083c6fc83ff1a1a013c2e285d31c1e07a4709851522d107a607b8e05042a37bc10d8e19003e082429b81df0bc607a42a285e9829e36c20f4c0f71c0a086c70c82151bde007c10481df0b62431c0ed820f1bf2006400b800f15ea2bdc7d381e9050236c42ecc14f237114de07b8e050436386410482d9061e1a2434785f483d3007c11f81ff05be19f207bc5e907fe343410480210a6e383c0f482e705b2176407b8ca3226e0c4c85d8e0d21d2384c0a891c58d3a0d8a89bc0f7194617640f482e70a6e383c1ff8d0d00421a3c9068e0d21d2435470940f783d20b6457a8af701ee4712874c51500a6013c87f85050de61e7c29845d98a6e17a400f9136891b006475c41e98a6e17a4104801f00422bd457b920903d2386410b82111bde37e40ed81df22ca080c0ff8efb0c5e176411f836105021874037848d081507a690485371c1e17a41ff8d0d00a6082400f802115ea2bdc9088e130a2a43a42d2920f040637e41058def217638341f280f519461414201875d0ed21bd420e81e921a5483e2f485d906b943a61ff8d0d0412007c0108af515ee077c6f7820b1bf2080c2e280f5194643a4907521182a21a741b050e987ca014c28a841d0ed61bb438d90e8a41314dc2f4801f226e1a641ae5137841238641088df904061e5e77d85d48a6f082400f91370f2e386410b8def0a6e1a1c34481de8a6f08242f4801f0f2e38641088df903fe085c6f791f915ea)) (q (ReplayFast.packedGroup 6 0x3ebe0228fae9d7b117c75e50cb80ce42fa863c437226d04860308120a16f112485b453f80de14fa758c0411d6109860668260813b032c04e50af845e43b2854c453215d3b8e06e8ee28b6708a42d950978452431a848c227238d423e09f91e0a11b08bc9084e8d8c063a3281bc14921d5409e1a890da8fbf19043ef501f874a42325b5c225211d1f6610f87d88f9300c43e447b384561eca069c0d316d5403603e91baa017087488e4fff828e42fa7f5c44722c5289e0698a269f5311448c84fa78d1e40327d2c4471fd53be60d78ef89deb111c77a4ee180663b827bbc3c7226516e616c85b89e971d3c36985509def15ec80f4a47896a291a0b4c22b02d13b8e112826d05913b7e22b822d0be90c1e0a48119060e474a1ffc40b07fe103a76ec44101a21b3a755c0df015534c622a854496d701f485380078ca202ea001c6511fb90006003800300021be408f41c583b6409c0ee41ab83560712552c6870b7d1bd630384cc8b7714ec29545b38b6e077a28ec0dd0ded124e06b8fdc812f025c692843b1a5210f424944c381be125c85c44358c02184413e4097812e349c21a8d29086e124e695858519f106c607282c8812f025c0d88ce9090e2dac8fa849102ee34b2243c49523e9029e06f80a6883f08b475541b1883e3164218809715462a940d884871a5611146988431154a2a8c8b185b3221e33e2243c0f307ce011401a814b0816458c8668115090e124c28e868f0b7e19f426182d71dba187220fc097083e2dac8fa849102fa34b2261c5cf098610a220fc09700fe037c8f24097a3ea107c69484411a56110c698804519f2025c11684398cba343220fcd29083e1104695858119f1107e1f384311a52110469584431a6242a40228035154a2a8c87090ef094610e4234851d0cfa107c0a580f5022a16e616b8024883f34b417ecee316d506c61f381b11a52110c85d8d3083633b7c5b583e7008a00d42188aa5154616e48fa84911a5a121c8b190bb0b7634c42228d2b03623fac77a851d0cfa06cc17e802501ea3b8a17ecaa515460bf45f580870c3a192c7db42fd95462a9469884451a56147433e81b31a5a2dac21880ad0dea022c20f82fd0502039429e91d4883f46ac112841e85fb06cc0ed82fd1dc705f462c46f58dea023c308824b0bae456c10e903703fd06c61f38d2f0862458c2dd8045006a2a9455184c3098a3b545f581b11dee00940458ee29def2a9455181e91dc7064c67445b9892616e42064edf87ce10c420590bb092a34c42218d289dbb022c0124edb8fca057c0124eb182823d2a73ec6b31ffd383e22e84809c1b1a147f44e0b8a563ddc2924a19889210a2509ca19142615ec5224a198afa15e450c42af828e06a2153c2af0c220a9a148c63f052137e60a0812909f61562626c1cf036d2bde80584a68947128c253862d22c52bd616d8fd48f2b187c88c476381aa3f223a2c67106711c5606d86f780fe3ae237ac09f0de3091404746ed989a39fc2588e7c8dd719bc34f46e988760f9425791e28dbb050c19681268bd3132476291f51dba19242664533881647d41f484c688733fac1f38ed4883f16147d140a7892a029a202c427238210aa1ffc62d0b7d0d2e25791f2801336c4004830980da01a40d443058916029205ac44b00e5014e34d80f4801300240788d0d01e6359c0c78e168013006465180b501f2359c6d8834b1c2600242828e0d0a06481c70a40099b620c1405a80f91ace002470c834b1c2611141848ca30052014c0748019003e2bd457b83ff02de05cc0358b9b1c2a47fc883920108ee306c70680370f421b64377871b080a043a1a2c4c501790c1605a8ca307fe01bc06281a91b610a1622484c5084d02d66868039001238641a58e13088a0c24651802900a603a400f82851c1e14546d883051c1a0d1406280db01aa038c21c86cf1736306c70886e90ed21bd425880b5083e047c14385c7062e1e52182c34b1c2614540048e19088a0c24651850507ca0c146f785a708061c6c3cc8532868b328c00c83451c2247945cd817d0b0638521a2c0091c320d2c7098309194600e4222802900a600641a285031c2a48045cd80cf0a6f1e8420cc79d0a690a1668680091c320d2c70984450612328c02982850892111c7088e0d0a0a47ec1a24405880a0b9c2d285a703be37ba1a2c03900522bd457b916d019e0d12142cd0d0832385c1a58e13061203a400b800f0a26063c0cc819b023e36c46b38c1b1c1603547ee82a5050a01ca20cc0091c320d2c70983090df61e7c70b8513088a14d21a5cdb11c2e17a470785371a1a00e40048e1906963844221814f0612328c014805315ea2bdc28b84af0dba114470683e508321da436790f1068b032c1a246dd802e003c03980d523d917a629b8d0d029e005c007844b00e603542e2cc1b0332385a29bcca301f2359c0b985e88613328c0998d0d01f2359c184816f17350d2e22a85c48613328c09d8e131b6204c40048e19002e46e422a86571c210a160a0814d1f4907a608090ca81ef05448ed4009994600246d881e9173605bc0be8d671c2a03e408080ff1a1a0a1407b802115ea2bdc2828e0d081e16cc33e41e98032005c06d80a5012e384c28285031c1a127470a409788b21762004cdb119460c241ff8d0d03d21b745cd817d1c2a00248eb8097050b1604709409781c6) (ReplayFast.packedGroup 6 0x8fc15546d78dae494a131c26304de1872203c62d1e32101c0125139848644e209fc13f0255101e20384a0a6030e7c958435f86be3eca97fc15919ed488e3479222a5fb194481a52fb8b3e49ca968d2d10d710bce086839505e54be607d812ea5ef08ac772511b85aa0c4c079911aa5eb00d401784a8a5e7007c0b152f1a21204ba333c397046e188c3334f698c3e0ad48208f691f353c3603f91fe86df0b3c11b81c106de468417a454b89e64122285c50b1e1a152a7aac7a709aa3d52977c68d0d794bb605682b0a5d7184414052e9880e0fca8d3d169234e1562973caf5220a0eba972c4671e0144662cb9118a5c7035405e5225a32a0e6c912526d85ba49b2970c68d0c660e9c35d435f8c1e0d7a96fc6c725bb3b447d95223a57a488a96dc44f098d4b667af8f00a5af1b0c35d51bb874641c43468ead20aa46ea828c2b320a115c62338570a5ab16743459048a5a7055c6a84fbb889a14aa2b8c5711f764b463378558a1bb01ac86e52cf878e1b1a966c73b03454aa6954838886db0edc1b652cb88c61292964c44f08254b1e0ab8d4ea58b05ec5bc52c385b60f1c1d290009eef090c7bb50358c66256481a4e0f88a2104a3e7c7cf1c1d4b06345862b0b854afe11b838f076e16fa95ec0350066170a911d223099d07de79a81f71e394aee0d7827ea573119c25352b78bba25dc86c89d4a56b1de424052b3824a13dc08152b1846a0acc92952af810202a2956c15703094aae2228536a553090c1d746678cce0dba953c15b0aa1175632485d48fbb13b43ee52a58a764272951c62d09494a8634391c68abf19bc2af529f82de2e4a94ec10d10154a6e32884cca533142c286843d0a6d4a5e46a85df11ad4a560c58c4ea527010c02285daa523186c13f4f338af63cca684c4ef1a114a3e0ac8182a51b18bc2e0528b805200b428652898c5a1702943c15d24851f762cb87dca50b019c8ce40f581ea045a941c71f001546ae16e91aaa50311b42ae4e9789aa383a3e3c6ab05a23db434a8e968cab0ff433f859508be159431087b70ef21f1c3c98655090149fe1da823906d949f61d9901ca4f7045c651527987fa29823bdc77b20c149de1c883b5047216fa93ac5970c821f1a939c4f30cf941862b29060a4e33cbc67b526f8046101c8e3526d85be0092935c65108da1872934c15b19ed499e0fe833a8e8743643a18e8aa3333cbc7549198a4cb1944263526380de01b42fa526184ba0614395c7050e5532de6bc9195196d1f7634887dca4bf191c2eb52398c9a48f2720c451081533de2b292388a37105c28d87de996333dc6588e409a1311842a84c139bd6304c0cc8d08a47b118c91e41f9848e07e40db52598956111c2514f4b806600bc13d45bf89de05742b2845f1e963a42267c4cf24b216fa92ec01d0042058a92dc3eb24b3114c205525789be118c253416d804205b2333c6670f8d48c62b29230a4ab2a647665253813618a412e42bf80da019c15f41a3816615ec0d15251994a35a40b78b9c981b340c0cc8c0ca49f301c67c81991b951b7607c86dc9c7b05ec0be8dc899ef390428185071c7932d66078d050332379a658ccb10a0232d2602cdc319ee0664602524da49205ec925cc51191a06645ea5249972a2d240cc8b64a48f052485f524584860b541d083869ddb0e84776524389de15ec2308552a48315ec3e6523f92de0d0c4cc523d89be133280bcecd00d2405a8a5d14b1e360e1a91dcca91ae205bc5d152318cfe0ff4918923989de48ca91bc15918d148d683292089f6b1edc3bc8fb4a467117c2a8519381020292141d19300fe0a0a370c6e10f6148c689585aea45f0374055522d8c02183c25043e987d21042915c451081d48a63188ea0a44f0e741cd8898a437486c6db5225821a31fa911c1d100492bd61e28af4a3ef471c8fb840a9e2f007478b4ffd9ffa0e0a910cd4b02ea2e1290fc1591ab14876035806f0351486e63d81731a9548662b381591ae147ee15c91fa975b32dc6bc816f1759485e4b883431335108e0228423004948561108200a427037c37b52118bbe299a907c1450251482e2f6920981c206a2881c1fd2205481e11682c89c83390465b85051c7d48062b5856713f547f60868567195147ee15b88889e6b0aa479a82b0a3f307dc1535157a2ae17cc2de51f7a38e01c422991f69e433c8410051f783b616fa8f9c4ab094e00d478c43ff80420ffa8f6c641082e146c2e651e9803a13f28f2c06d0442044c18851e381ae0b228f0d14b1e360e228e3c5c322ae076a8e2c2db20c613cc0b084f90fce07dc0124e299c5232a42828e1ea377434c8504ff39fe61d3a8dbc07f0151428616a91b701e63a8c850830ea36f0b5488d81dd00da089c089830e8e8708bc22685f4863f0c7c14787310e85021e7e980c3010e0e1a322c645056608d481551ab848e07dc0db51a788e600928cdc1fb036d45a627c84710ab1458e2338f0e9d6b139c75a502b88c240ac8115137848609f288ed0d321e9446611c864315631aac55850ff87320acc11a8f9aa1db413c3088f76a1d7090c89950e9889a109a86dc4f31f01428e31a915521460a02869c01b003e05923edc6bf0c0e1f6a868c2b5046a44c412e4f238c66090c79150cd859e0e5480a4001807200027d5c6b31f553cf63598f3c9fc710cc7f14f37849e3cda28dc57b0a35)))) (q (q (ReplayFast.packedGroup 6 0x11ec58f4ab98446080254bc2ab07a5153e230854e95232b5c2d38afa951b1c5c1884a6fa42229822e5c6910b9522ae455859f0b3a2ae42f591730d3a08bc9a683510f82115c2298e8d0c26180c08c8a9714de29044b992a9152a2a4c1cd865d07fa2a445468a050f661292537c8ab0b3e167455c85eb06a245cc117934d0f82115c226845302323a348b789591c1a0b2405581a9159a06f632e8b0d15fa2b5c57d8a8d14de462409d8505019e11ec0de8fe2952f2cfc54b865d25522c044ac82c89d1b2ae4455859d0b3e1f0422985eb06a24d34117869d22e61674530859d146a256446a82c905722c0457d81190a0a2a3255cc8ab0b3a180c33685a106a60d448b78fa11d1a25a45308a350d7215fc845810d15713a367d08fa90c26180c8bf8ae116723a3412882b903822c144ab82c922a60ff44a44e8d9f423ea459c86130c06462443a8871148223747ad83fd1d1a4614502518992b2383446183fd116945fe2cf85df231225b453389591c1a4a5c12f89fe8b434d142ce85a10cda29a452f8fe9147e10448bf8a02a30b454c8c2518f951a141457d48aba6824d2c2cf85a10b3a17ac33686a30a763bfc22c918f269e182c30986770ab2131c50988aaa31f16742cf85eb0cda1a8c22c8585231d4d3e2c0918ea69b16742cf92f580d64bd29a5c59f0b3a4d042f5866d26754d0633693410d424d149a485ed24122b529a2c59f26894d2658783e116094d1e15c88c2a52f16742cf9296a68b4d0c2ef8a64a687167452f5337a66e29a29a0c66d0d422564534533f844a077299ec58115a94cee35184591e714ce622c85eea66f19b435052f580d217ba7b4c2351ed146368c68970a59b14ec82b52a992e649ce0868a409e8f11547a347258e4a1cb21c1d2a907051bd630086f4a4830b1c13f51dd88a614ca89fc30106b544ae936867ca1d3137c264508589e64212781c46d1e053f363428fcca19b192c0fe83bf2069422601991dca10b0104022852ca0cf18d4750502b816640960868bdaa01303c481240b5808a02d27fbc61b0c124bd27f9c39701363fcc8034f1f859e419a72cce4d1986141472c4f078f561c1c2fcc56707360434947429388be3fda146c2930bf20a321b8c3b706e10a3e321828e8d8318cc1d2824321121b02781c64d09a13ace231929a9d231a446604e71872a056c804454f8af6153a725c23920463d9c74845db821a32fa1f6c3b721990efe2ed85d707da43a2147c3bf1e0607ac7b3828e9a67117c2b4854f20ba3a3a660c6411e0d32ee341810d05e92d0608b919521092b7e35892728e930e444ed4709897200cc01883108cd333042838e4a8c8b00ec56f43718af60dc22a9c3bd0c890dc60ae84611d661c2478f87490aa619a41b84b038d9602643674a5d813206123bdc09b0ef528f60f287e693ab059c85c82430501094e2fe825293a3037485c49a3a60a10947f8907b024a3ca23bec5051975143627783fd0aca1432346c3fd1a651a262ef87de8a371a4428d44b98d121a3425c877d14a512e625c866f1f011df63468689147a268c30f89d10b2a1aa47df89251f6218fc1de8ec11442191481588d90472275c9228155259a490a25cc9d10d121a3425c8fbf124912e6346868913462744347866f09721dd67608a20897318fc51e8a0107fa187c26a845d016626e45298775097612e42be8415149614947f692d90a7215fc2f58a630826177c73847758efa1dd42b58e96937326e492049d381ca13a24e8c6890d1a29a24e6c44d045217d24e2c649227d26e63c08ef6935f056492187ab0e1e068e1de81a293471a34347868914b924e62ef8a5c91572c0c32e8b408f9b01bc03684858bde1a9a1d3c9d3074e3f844e689af1372187c4ea89d125a2383434289c513461ae435487cd08be15941fe912b0c661e9c45587790caa094e1298484874f158c4d789b90ae615bc4d189c50f9a117c3d387b70ef20e9c4e683fd0c4a1e4c32b8480874f26e44d787cd0f561c1c0ac8ead07164a3c0c2810d013624e41d388aaa2571f348959030935f275496889af13893f160428fc4a66b112c2155333810a058a998c0e105914cbe0ac8d5aa3e3115c8f849af8af63b044d74ebd8ad218a404d8ebca65b13542bd8d9c95bf082c56f532b8cfa07a42aa816aa653035c1635327a212049a992c6850d714c8e34d851f0cf9426e8e6909a8a3b09c428e46ef828e0442087c6ef021d045605480ab236e48bc840801900ce045490d530f970e05f463e477b8f260ff43bd52fb8a5e1414987500584924012958c39d256149be316926ea4d71ac4935412180b204828cdc6b125f540c633f9030a06b1ab481a47938cfe1e4a16ec2dd2335410631390409e470e9479150af807e42ba848c1b321214c8603485f48f9f13543e7531f9bce32340be8b94a5a315bc3618f5f25a14c7632c8af2a637159c52153198d1a3f3298bc56714ad42b603790aca62b1a347f44aab89a62aaa989c62b25794c46279846d1d3244ec2bf8ff08f9f11743e743c185a20f0480a400b8ebe002a987c48109a6163a1b4c23906d14c3646692e112c94c261c89308881b0f9c2064ecf8d62167c3258ecea0cf056c833530b8c1e12a297ec6ad25f91f6e2b787da8907026c3148482a613056c80e530782b648ce2b49232a60b10942964fc78ab615743378fc6a607) (q (ReplayFast.packedGroup 6 0x1a822e0c033006a18b495e85c10d0e17ca538c4b905a62b7a536c68b2625299611f8633166d296e834874f132f1c142fc4995808600fc30d860f056125b6111844d21811036223840c91e3009c01b917891af0edc48148ab865a20067688fb307a11f1e7608fed08591efe84584b923a50ffe03680710232044c25c83fe8f6b1ab435983aa84cb09947fd47b38c4a44a2258c7b31cde12c473647b3896a12cc735475f8ac215d2025c04d00961d7c2f0477b853e02ea2e3c0d70b8d1c2611788948ce7110426e87890a61197e30586130999191607181a88c2b036c1574603829e3aea2f8c14120a517260718ecc8b8f0a7c7ee45a181b63b321e7c0d51d990d8e06786d885530534904425b84e20b020dec1bd0776096a0dec2a90b8e096c1d8860b0c2a22ac15485a1079e23c415881bd0cda256445185c9201a0d8c53845c987ae096a1b1c09b1fd225fa154c25b076206f4455860b0c2a19b41e788f105520d8c350934526910f3e1de825b879e22ac12d899c879f180c33686b9079e1774455859d04b6265c4ac88a30c4e15bc7f4899512fe1dec4c543cf9156096c0de866d0d42266a12dc3cf04b6171e0de8a690b3a167c336933b0d4116862cf85a3043e080a27fc0d5055d0f3e12d81bd266e4d348b981a922ed0c361bb83aa84b70c3445589590b420e8c12d83cf23f60b0457c425b84b60c342d083a3037a22ac2e384ff06c63d1227fc8ab0c16185427f45c792b206f42e38f4484b70c342d083a312b2096c30586130b3a167c2f593451662249c52f89d911b629943138f6d0d2618ec15c874d160a1efc3da829f0b92197c54384150962134c2658a228b4316842f8864512b2167446a859f11ae06f4301866d0bbe2c3c2f586b9063245da322c9590b3a23542cf88d7037a177c2e38b0e8be316844ac81bd05722bc42e381bd161e3d149a245c7a69a481a2d0c6030cda1ae41a181bd0cda25c47ed8f45269e1a8a1b1c59f0b46088c101430d8cda180c1b186bb037a2c241a188ab037a0c344b943198b021a8a186c6791612167c336830d061e3adc18c436386c616822d4c39513b516862c98959244d164e1cd897286c722ac2cf866d037a19e41868eb704b6182c30a859d0b460d8c02e805b007e20040ee82ab12b23ce499b43638cf2185412d8363070e22ac2cf866d037a0c3475b860b0722240c4ed895915ae13fe1e882a886c70e4433c88ab0c2a0d8c2f8890286c706f433c87090cda0c3c0798f15010a22ac2cf830d1d6e182c30a82ab15ae0af480482af158a2a7c55f4319a01213fa12dc8ab0b3e168c14382070b260f3c57581eb06c6096c589838f14ce256446b425b8b3e168c4558287040e164c1e78aeb03d606f4585834312da0d8c11c859d14b60c7455383190cf219b41c583690e9a1ca4533895911ae0acc313825b03722a322c9c59f0b4622ac14382070b260f5457545938b260a1c0de88ab07aa2c2c18e8ac9154e05049044593850e22ac2c985a107aa2b2457c914f05122a022d0c8ab050e185433c83d50711164e2cf85a311560a1c1038ae30b3e168c4558287040e06f41f08ae489ff2a8c18e8ae886c70e9c0f58902844301bc038835a837b08848c88221115606f4336806f00e2114434f83628953052489f4221837a16742d1822123460c0c11381dd12b229a47d08a4109522ce454d8507267a2d12254c59d0b3e29ba218c22b0361088633c866d086206f42d08fa10a8219cc2cf853b1f5e054445585a30456080c2ce82210cae12a45778add16762ccc2e385a714b512a62ce86030b3e19b4072857f10c21ae49084221837a3e84455866d086208ac7c382210c2619dc3018ae1165a1ecc1808a9b09fe15fc35c8b45095215645e08a0489ff29ec59c8fa10a7622ac30985930b3a180c2528b4308f625fc50289fd13d627d481f91890b5213fc3e389a8886306f433684310d3e1682218c1bd08621674301866d160a2a449a186571f42298457f857f0d7110c632e86591686161456a4221837a22ac33c866d07160884189835d1f423e1c0a88069045606a41ef8ac2844319b4301838b0d7610c402d822b0442191430a860b05560aa4018838b0c16184c30a86790c061d241c380f31e7a41ca322c66d0c060e2c35d88ab0c2a19e43a485f187aa0e02218c8ab0cda0e2c33c814906b6180c35d86150e92446c1c341bd8c2a19e4301866d037a1aec21885f1248e2b322f8c5f10d3a16742cf87c11fbe06f42188b23163619b430186bb0cee1c5c2948aa30a2a293226dc2ab07a910c633685f10c0606f435d822f115645cc2ce859f0f82115c8c3934d112a1a7433c8ec3148219b430186bb08623b8c56d865d152910c62ce8a610c26180c2528a0507fa29d4549817b14ed06f611788ab22e60d6c173859d0b3e1f0422b8431230e4d3444a85f10d3a168c10186130c060c0417f81bd05921ecc1288959094a290426d8a6d1409136e2ce8a61140a0ff459a8b33159e16745308a0509b60ff45768a93027619120ded187269a08bc8b988950be222ac1ad830105fe16742cf87c11fbe115c34e866d152a19745808adb146a29040de89591fd202aa54acb3f16662a5457f8505268e25645204adba31e2c022f8c59f0b3a08bc45585f100de0d8a56bc59d0b464cfa536cadd14da11ec56d4acd870e1d2253aca75162e) (ReplayFast.packedGroup 6 0x360068f46816b003405a4acf801a44aa566c00d23c1268e00689a2880f00342034ac5801a452a561c00d24d92afe00691a6884700342114a93801a4712546c00d1d692a060068eb08b7300342dc4a6d801a3b6a4dcc00d238521c60068f36883f003420f486d801a3c6a434c00d1f5521960068f3c87e300341f84861801a3e3242ec00d1eb5216e0068f5c90af00347a847d7801a1f5a42ac00d1e5121460068f1c907f003478c483b801a3c523f2c00d0fc920e60068ed2906b00347644025801a0092039c00d00e520ce35986b102cd20b641688331c4a11ec70f483388fe2b32416cba3174211e45cf447580b206a2122c281048a090c0b1408d811a11d2102c2052032088c353482b8cee19d433792f0904b193c323820083ab469435d407180e212548df81d508250ffe1ff806d00e2044c08c802103ae103a3fbc63f0fed20863408a9287870f0c72542538bee094a3fac4b90fe9207e33a81688a371acc80243bf8c1e0efa286c67f0a190e4e320851a85e71a0c179436f87260dba40ec62524610d1606c834480c711bc031477b81ae1dea40dc3c51501205e2b9922890230b7c959480f8972404a403c4b91cf9201625c9120862712e4189430f89720c3a3fec4b9212d1fee0a4814b0d4d199e35586668ff312e485047f78c4643423fac21d23c9154e35485528fe7464476a47eb8972446a179c2cf05e50dbe340836e8fb30e44956468f8c4644d232ac6a90ca9068e0ac81a2899f1a3c26747d38c423a5a3e5c00d08b208b47a847bf8b6e0fac9064781897246d22e0c3a315e907de00681610c1e11b40fb45b59726377423d8dd481a7137c7e184c901a64382188c4b9062112fe059863f097e12f42fe865d20450b2603e91fe858700348f842b587ca10cc20142b3844e19f42da85f4851f08d415a87d30e4a494a125c06b00d217ca0b6c00d0d3e3e4c1178ff882d3052c3df40bf810a1faa05cc0e3055d023e00e816c80cb0cb418a84b9264d018e12580b9011d01867978ea91d5d017e006807302d208b43504035a6121d449194033884e101421585cf099900c619c87d9067500be00680411ec1004e7328bbd08f6397a008cef70f02490a007cbd7193a0a2c652400d801e004c40f800d006a12e401880331d460e843fa809b05921ff4159801100c2017c01781a9170900d60078811002200bc019803507160e3c13d87f4806b003c4388811006a203c03182c90ffa0a3c3f94063801e0b2415b87fc806b00340078f6510d10046006803500c63e9c008406385923d8a009c00d09722afc008c00f05921ff415b800f10d20b2402f8063058e003c0068f6510e221740318065002217bc323800f1f6621c2008c00f101e018c164801103fe1ff4438925f10ca177c0f58dfc801b003c164805f001a00cc03187f70ff602fc00982c7058617743fe882d103e2b143fc82b710ba1fd40e080b318290b0e16187cb00c6004c3fb800f00ca207c3fc87f51ed621742e085e310d11fe6164805f00c60b1c0078ac307563d2a3e5c2c900be018c163800d0ff602fc00782b7184e02cc41640138ff6004c007882c8027004c161c00f05921ff2009c00f0f961fd402f82c900c61f2c16180650ff611dc27487f9001a02fc0098fed0852135440282b31c4e12d47104805805e00cc5a98c1704aa307a3e5c7f91f6618043e547ff8c3612923fdcec10ff3003c43847f7801e201a3f9cfed10c91f2e164805f005e00cc031861124811e3e35c8633075112c636186b8851f08e4147416b8962310462184af187d003e3e5878f1c1a29b402f801300c60194007883f102e3b047f6882509d220e421485ef09aa177c9668e79082e20ca007c7cb0f1e3834164805f00c6003c3ff88210fe6003c3fb856f10ae1e3c9709145253a05aa3fbc2c9001e1ffc3e5878f1c1a2084342805f00c61ae431987f38fee0b0c15a8a8c801f1e3c536800f0026018c03292d11fda17bc96684fd1e8a1a143568fb30d8e180430586bb23be19f417b8f888f971e3c7068a6d0592018402f806300ca21843fc883510364b444288ec1105613544dc478f8f1e29b442d478f85921fec43692d110aa29b4018803500c601942fa861f107619fc2b387cb25c2201408687f3103a0ff422f850d199e1e3c32b92b48fe718cc164805f005e00cc03185731fee49023e5c86d25a2215441d856700c6019453685f50592017c019803505861fcc15a8a8d103a15cc3e58e1f0b4e37c2546c02f006a2a323e5c031005e2e9c656817d1c59189e31387ca959b11f470e4ac989723a8a562c033006a4a22561c2c900be00bc01980630c6a090c9204abf806600d431685c2954f09241e2910295470a6419d4a9f8a0a39ca54dc2ad1df60a9a54ac0391df92a0683182db1e5a07f43f341a187760682532c1930316341a42fcc11031e2f9a40acda905de36f2164cfbf0591202e645929f1ab10b26540883f059221c494e880b0fee299431983a502d6215c2b7932482d72054536885f0062003c00680350a8e056c0b58c7107fa2a52405c83f14da217c405825f152b38344104a93873e056c1b74a918c6a09fa164c83f00be00bc01a806310e229b4970885f0fee0b2415c931510422a361fe809b173d2a1e7c88de895033efc4364a7b9aae141463447cb8b2a1f2c3918f9a94ef19fc7de4a758ce2))) (q (q (ReplayFast.packedGroup 6 0x13325ebcbd7181520ee081883a98871334264846b0855168e2d1867c8087010c10f8072902b205417582ed1b5531066208d69032e339a620c1910316343a5a5cb4b16ce062c5bd4c3f8876100a578c03f15e1305e1e58ec120f9305632b8d1c974f201496f4ba1974e195c5d04bdf9aba195c6aa4bd79a0206646ef4bcb990e195c6474bc19b6a195c6dd4b9f995a195c6534b87844a08ac18840a7889e029a558cc0319ea06646dc442385720adc44042d988ba2ac2053c0df014d0b5e16b82d90b72108c1f946058c0a185c2534b83856e22125a9c2b710f52d1642c85ee96870f7c7d14447808a111c0394b3f8796406a3f6c2b9056e1fb2053d1d5014d04ae07c812a8117022c1554b3b8cba2f2a59cc65d19b916f634385bc966b18cc8ff827e966319d4596c141029e149a032c0650d661abc1e84ad582e205d45ae4a659ee631fa523c3e11a99217e350833b25ea06bc2e140ad815a299442f40ad97ea3394002c1991ab500063428fe91d823efc363907d0d0a1ab400286a3029a3ecc30591d30c021aec9688b39166a02b400090110cba052215acc23169605f45eb414996962f5c0b78bf6815b1a1435680050d4605347d9860b23a6180435d8fed02921b1c34f92d1056a06a480892f523a22cfc2d28b33062e02b40cc818b15aa31dc6cc90c71b4522ae4558199174922ae0b781991ae51f1e5cc8ca102de359215ac2b516761a142c08b36856b1a1415a84b08f8334645b3817d18a90ad615a80e100d201ac00086850d5a16047d986c70d462cfc3058065060e477c7f7865d1a2231542828d16856b0004002806b0d0a1a8c34f917b01c201a43568ec10d8e3fb403281490a56197468b8d13148e346a000c001000b160459d400180021a1434f80050bc60526342869f089a1a8c117917b0d5a3b0436387c700ca3e3a002c6850d3e11343518fed0f81000659c868516624b5c34286a30d3e08bc35682ff2346000484881df0cfa008c00f8005062a1b1a002d2d10b7613f2000cb2d074a1a14351814d0d3e08bc17f835b07960c5c8d186ad02922d0c59a85a50bc616dc0e7820125a2160c0b386c71d9a22ac06280d5168a001466b8cdb193e329c5ef8cd118c210f428984b5041a04dc0004005800a311c73f81991a81001609d8505087a3d643cc879d0e36100c15a80051c06388410691a8968b364469d818b18812cb634286a305fe053434f822f165a1b1a5a1c6b91fc21af431982ff224d2ce606d8b3896632cd45984b3f8d0a1a8c34f814d22ea4b5c1d192de96771a142584b398d0a2cde76686a2966b1a1415486a29667496c33e4b318d0a1a8c34f822f029a3ecc36386010c221aec13f8b2d06a240fc7684b2d86b60f1c1d44b23857221f258fc53b0b1d2c6e341905e962f20fc7874b13874a3a72587c14d01c60b0a2a6c4f10af215322cec23f0b3a18bc30e4b0d8c9640d2585c4510d364244433867c9613006405d4263835e3bcc02184530b6e3b84131883f239d29de884914289db13b42b58a76960b15bc7e34b019ba611fc5c84aff9af631dc1768d6095fb243445a89491ed227f257dc2390c423c1257cc16f19012bc606b807295df2bbc5e78b6302e62e0a577caef1b4a05f463b4aef82de05dc67044cb88c619242654aed8082010c19e4aeb8086088c039466b8cd632ea206c40d25b6104a574c17b19192b8e27184e100e519fe33f868312d123565c58dc502f63202469ce4f198a141472d48d187fa1e9c3d287790f1a41840bd850c84af095c2d383c2919f056445348c99192197432c8d9e919335b432b8d74918b196471348b99f761a7a0ffd1ad03fd22a60848ebe9123026c44842e58042008c1724821821a2082450d0271dc22b7a1e1c3c311a9220e25c83510d410f0e7f688cf1f7e1b1c7608883076222e446882b7078622a41e388a101661a4c0f5828d0e5e1ef46608ae311890f0e15b83c315d22322468c8d1072222a2468c38b1e6243b444188a111a64b444648fed11a2233c4628aeb0d2607ac8f688b895d73b0446a4ae391aa2b8c760888311722bac46488d106e222a2468cfed119e3b0445c8883259e2284160857b03d60adc6fd88d10a760812575c8d515d34b444694ae58046007c27e4ae39f7e2352570c06706b52b7e169835106212b762ef904095b733141768df695af05ec5c342b18c9609241e281fd20c6206c79a808505612b56621818b1b29268e114822f0621265605b82bd260509061208c4c90cf0fac2074863892a102a133c0df04ce0c160408304819b009c06687a0891f181c307848f010247fa0fbc24920c60f144ca81f690b31674343867c8ccf1e9c3d58f430ccd214e0ad9006906f205c401cfeb01a500368228f27044607ec21286492526268c2929305024a051442a800d09a11fc676284ca815302a40558019208d093e31686b30c3a3c3c127926f00491f8606f84e88cc701fc0b14589a15a1622330c22706b519061dd82b70fc1061e433818710a64b444314187830e159c41b4519805600b434085ae830f061c28c839d0fe11466431818725c20e6c401418790c6146441b867f10b218ac0c383a70d0640fc40141878cc61984013802902b6061c8cc86fc8a33009c0148159030e1c043c6883709de4a2a0a4c149213501960a18064896f1a4420b86410aee11842788519096d) (ReplayFast.packedGroup 6 0x16145ef8b3a83b33ecc30086af0c16001425c808f1f9e4b7c30882d5070e07a47df8ec1100e0a0468e87c11831075e8aa81d91615039e34e84511fde383c17c8aa48187023c0028fcf0d8e203c96e408f9d823ecc363860b000a023c252845103663efc7f682ef0582150c70683ad10764b3c40382d5229a0fac27e922b003e005c00c82070186075c54680e723ad075e4d1835703ae08c2177cfb30d8e001404784a508a218443008fed1f7e0e841778c9d15be0f32047c0051f7e1b1c0478c9d05822b7c1d083cc811f3ecc30580050972150c6a0808f1fda1804308854105de0eb400093250afe308c25c86a11f664b7c56f82d3067608a41b042ef897209fc17f81d303b217bc350408f800a12e47d9860b0c1e3b047df86c706ee0e8c56a808f1c4a15742bf8cd8811f00147d9860b09722b543078ec11f7e161483e85810aba27e4455400585de3ecc04780051d8206cc7df8fd314c9329e0b380ac85df00147d9808f094a25f40d98e30811f3b047d98005094a3efc04782ef1f6e4382177cfbf1d821b1c1778e0d07550bbe35783730186007400c856d05de48aa252c60f0c0233b42bf84a4811f3ecc00281b30c021b1c4be808f09224c9418680ac811f25f47d980050366438404780ac92fb1abc0a28129004203f407d8df2811f3ecc30586c70d5e0ddc1d585710d0a329c047897d245506ce2c0858521c1001600281b3237a1b1c2e38d1d1b1638c6926924e9b170c3496890109a3b053c9044c19a1ba274c2c64245996a49240be924a836706cc00291bd1d823efc122869d1fa630141f08ab092fb07a442c932b0aaa47a202fc05f1f45217e2838c8e848b00147d9860b0c22180436386af048a1a1499286bb1e8a07a41bb83a904fe089c6c587c18aaa4162122c1b3048a0ad62bf8bc0848b1b1c002830d19ea06ce7188581000a3ecc30586af0d2e07a476080010d8e46f43008fed1f7e1a5c34e87630b0a053c0d4830d048a36d497a8e412542170c0d981af10be0ad44be888718321f040cc8e26856b19743e082b5033238ac70b81811749309e32b865d1c5e34740cc8c269c63161459d800500021b1c186858117bf2f7c6fb4e258aea27e42c68fb71ef1001600286851f66183c33785611c4a15d44fc880a9c4b3ecc30780050cde1a142b08697029e48247124c49896a3122712c5850b0238864fc8df698471a745e04005984616047d9860b1f7e388402d80d715aa3dfc7d6818b00093886611857f0b02336666b865d1ee9308e66c8a651d823efc83e8cd91f661804992860f0aba27e42a1860b0c222b549048281110e308a02dc5430a82016a66ccfb30c024c94307855d13f2150c2a0860b1d8233642c684e901b20eac357904d22163de266ccfb30c024c94307855d13f2150c3058ec11f7e1abc2c2907d0756413488592091157378466c865d0f8222ac0a44cd79aaa335c6434df19ece424a653c37d02cd095e70a8df104ae387a5c6c47d08f22e32174c2e9194d258e32e89628407080c1e58200973f2e7c68a4e19949604744cc4dfb8cae197470c4df390b248aa336c66d22e61a826c5c6a105f237ea663c2e100492f7e0be818117be331a650c17f02e6353a5efc657197d2f2e5ef8bcb02e2373432b8dc68cf318d4134861c85df13f442c42e985de32841748c9080fb00fc883807d0cf1336666c865d19512dfe0be817f16fd34d631a828099db1804985488b87220e6c1ce888a985709b49464c1997de30ac18e8c1897fb34d46768bfd032e362a69acd351be62fba69ac191031634d270ecc1b1ace062c6864dfb8d42477c7c3405f87ba36ba02dc05f00b60b1a6b0c6850d7934666948c310316360a611cc231a32062c6b84d43853e3b1a60acd611b912e8632e8c1496772e8432c8b3a973f19646a14b39973e196459c4279814a09e40404df79bf637da702c271245d37ee32e8dfa9c070adc1484c4b983e19646254dfd8d0a3e1a6fdc6571c5937de71286591d0537d606b805e9be7063461c4def8bce01ca6f0ccd9178e05bc6cd4bc19bc22f026f6c1d915bd374e0b181010da1302e8698ccd02ca21546054dbb9b622e140bd8c7a9b6b45a478b47ff8c121ffa57bc4ab003a11a457b4dab855a45ac3ff4da982f206045bc4d9f8112158269dcd3b1b9920ee1bb83ac8cf319e433b883a9b3305c46ac413f81e204fa177cca705de0bac6f6429985320b1a6cac06b00ce15126c8c4590be601b42a24825a1ba41942a24361835e20920a8c15106c12b560a28d4094cb299456a92c518d135d6317915695e308b45784d61972605d46ac4b91972205f46ee4ca587223292660cdb7198231ea6a0c6af23d534ee6d8865b1b8d344630390209a0318049754cf599ea34045ae8181191534060bf8e3d172533d65c48e3d18fd2e5e6e68c8f02f62e5a679cc8f172e05bc6ae4cdd889610b266bc16f172133461a18982999f18d42534cc182fa2e12656c17d172d2e0e15c8b82994f37bc70282ed194525f6443882d12f9327e3039290992f362c73381931871205640a8c7918fa0ba463f496392c6327c65f82ed1be9258e64f82eb05d2325a49cc93914c512de4a7896b12c612dc4ad4ca5874e27044d984b71391327e6f98cb305de38c264ec26b058131c631591c68b47459486485a2989b21542634c47807600e46794c0b810a)) (q (ReplayFast.packedGroup 6 0x4c1a6ccc0871ac1365e3439122991f35740b88c8e971749d43a64adb95b638da57ccd5115f22e2a6c8c10d16712ba66e58ae91729093612682e1036d350e6a18e3b07c2386a6c5cd73174a05bc6554d4387b20f5c7034d41974a05f4715449f8cde1a8213cc49f04f202aa24fc49f01012d5659c8b55167533fe35886070c1e119c8c94ced9a9e063c67c4c4998923742672c5130a2233fa64ecc9d1aa2066c67246a5980e064c6a744319f7e439a116c029004e2d820d8c1b1086208b43524bf399da30f40c68bf29a3b167411f91829a2b113c7f74ced832230f241cc8390809336e0c88d58987b30f46c7818b1a712a8e55183388007131c00184c899a71a8c664c671067532f62298aea995b04dc09d813d18ad3296169830e850b0d1400e828499431a6433e4c9d831e065467d46698cd23962628c6a70d461a1c89244a3971205dc6a743eb8c5e0faa163c4a3058d19a633485010a0632f2625c0df1d563fec2454c499ab6063468345a98b5225ca620c6510b3930ae0ef827a9847037c85c4c1980d64c8219ec1fd0679304e25c911e954b2a9487c4c098c120aaa5f0c68520912f7e1db8976973f0d645cf47f18fe236e216bc4b909e60b5a5deccc91b1a05bc5de4bcb991a2e540b78d5a97932f2466d816f1b392f166a392951b492f0e01f804509912e860fd80248a1713bc2854369876a0da25cfc35700e52e4600d92f2971b48ac9164b7f807e37d214ac295054218725bcc19318112dae76583a89593310456442d785ae466a1f2c3e508661072044c46301112d560b788c896932e845cf4b4381f241d2561cac30671271600689c48533087c14c4065865a019259fc69123d92c2e10590b096030e6c8364ad5826643f20e2c0db038903de34e80f690c7113c431448f8c2e123a0d5c20b0355119623292e895a714ec89e4ad18a064bea549c3c515252b2660e8be9031a2fda558c8c502cd235e03985b9134519e61de88d68103020433c4aa5845206da50bccd31b2e05bc5e249c99fde47d4296497d9bc212cc252465f8992197c7b748c58d6640b2455cb6502fa314243fcb4902fa2f52412d2810112157233cc6791d71205671788c51d09202e6fb8b3902fa2cea23ec47d1d022f3c23d8e728fe3370c1ed8dca8fc7429c7a491e7201a118c97e45b58fc616d23f6cad10f822b4c883447fa3ce419c806447d88fa2f0c23c8bc888fb11f423f8e6e8fc72e3458047c19bce356c0bb8b948f1f0adc15c887e85770af415d807282f31e3c3e08c8b02f231a23e0c78f194236623c7cc7f19423722378cde71ab605cc64644cb86fa0f42163c4cb058d187e405861f16f205f4634461f82ee05cc5ae44fd9722321a237c46f0de112de30f8623078512965f08b5502de2ffa1eec17316fd0d8600d81b50fc50b1e23190e10fe212aa15acd591a0a063c6f3425781b23f720e8c15702b227220e2d19d21e5023e22a808e81f7312473b405b9c5a095c5d140059f66001430586af02d1001602d8b3f000a20947f680fb09fa00146c882b4800b03ec002805b028a13f40948019237a15fc3578fb30c16444c5e080a3179503ee02d8b3f038a209402d91bd000a07147df825b028a04a400f8fb30c162b5434d86af01fa03ec42c8b6b1d8207444be922d0b0a00642978fed0082183c3f286010d7e12e42698815096d074600281c501ba016c0a2919d0251071602d814503a234c40e281d100b605141b041d1838a016c0a280051fda1abc2978ec11f6604a48de86010c1e182c01080fd01f64424992855d10b21a6c915922d09a6161480d92cf194a12947d141c580b605140e28d310f81071602d8145000a1abc7608fb3025246f4300860f0c164c942ae91130a821f84710405b800a074402d83dd1f7e125c7a480dd09fa0b1c1168c130cae2f5a02dc4fd07ba1e3c02d8fed07ba364400281d109fa07143e08495015a147474e8c1301ba3fb437b8c2b12710f7600281d109fa3b0406e81c5217202b202dc00503a213f4760805b0a3a429c7df80dd058e08ac60283dd249d016e2a18fbf01ba0b0416382710456016a3e0c4fd0b190746760800503a213f47f690a71b2207623c7c4df0b1907467608005214e3ecc30586c709fa1abc0e8878f03b201fc34b81e90cc605941be8555222107467d9860f1d82001485386c709fa150c2a081d10f1e1f042ac84fb0f8a076434e805e8f831bdc03f8fb30c021b1c0b281672022475c89b822700bd1e3e00284fd1d82429c05644fd8c06001202dcfbf1f66150402d8611008619c419d838725bd12961d683ab04ee0c421f5c1cf0b850d862a28451245a3eca118ca0d0ace285a02fcb4300bd074606f858c81cf2ce46fb817311910016073800503a1039e07380051fda364411842f99f7e3eda177c199189508c65e0857f1982081e32c8de9195a323a0eccab10cb2304a0ebc45513a507467df8824838b350c7e08ec681cf00140a78d950351030e68a8e270332307a047c0d909d1021e3c783aa800b1abc7608fbf1f661844307860b000a12e456a808f1f9e030c96f880715920b541c3808703d2039c0d984a503ae0fac58582c109fa07447538a6d0fda2ac2073c00509723ecc30586af011e3f3c06192df0c220b541c381e91f7e3b040438ac9100e0d5c34e860115aa039c0ec82c1038a008c27e85551c62) (ReplayFast.packedGroup 6 0x1a7c01280ad21320ebc1178241050a43e206cc0d91f910c162c78e6f09be0c142a381670a8e28942bd8cf2860b163c73784e509ce137c24884d30ac60c145208a2502b215ec79980111bc6375c3d589290a0a1c1c57a838b251d0c162a3899d148228940ac83bb0af6356c6f18dd71ba229a4282901106fe0c8c5a08c8c837b06f41824265837a099206ec1bd01b9337e0de8cde84f306f413c4de7837a379a650c1bd1941312e0de8c4a982706f46094be1837a2f8214ac1bd052902060de8080956306f45584ec9837a47aa763c1bd255d2e9e0de8ba6962f06f458b4b33837a2cca032c1bd00c929de0de8a7684c706f41314267837a099a247c1bd091d093e0de824e8a3706f428d42b3837a0aca761c1bd2179207e0de881e94e306f45384169837a05a2567c1bd159d3afe0de93269d6b06f49914eb1837a3c9207ac1bd01e9152e0de854a9d5f06f48824ea5837a49aa751c1bd22c5201e0de880683d306f40f44e9f837a477a029c1bd00a53a5e0de91ca8a4706f42914e91837a4422746c1bd220d3a260de910e9d0f06f48864e85837a437a402c1bd10093a0e0de91149d0306f487b4e7f837a444273ec1bd2091122e0de848a9cf306f47874e77837a3b5a30ec1bd0c3919f60de867c9ce705642a74e6f8a8e15d255cc3cb209e41341e382db0c8e434c3f39215157139b60ac8d5495732ae43534e6b85aa3ff488e87f89ccf01844df4e65837a1acc973473b8e76068272fca63082e292a72cc8871b751db63b684189caf007401184710fc9393e0cd8cf8825303e489e81289c0b11b49324dc79b8e294a6fac8db1d1e280a6e3c159144224946aac54f0e76068a683ca4d0af2295a679d32f14ad335e18b811d058a341a64eca4d133a0474683495f925607ac4af4c0d8e2e046408b919500ce006427d90a5017a02b25cbcc0d1bc5196e6e3865b172d323e236929a8cb7196c6dd4c49978231246478e0519e5312632b8bc11aaa381466b4c11993a3122183c1bd060d2fd64ec83c113352de64d884d513492bb65768b79032a06745fa4b7995da356c0c88c1095db37445bc8d50825f479c09780ac8b3f1bd42cf4331837a0cc41e848c5837a155446245d78ce21a8a13ac275245d167e2cf85d6825f04b4942812e95872bb4561447f89be11fa5f9ce891be92cd60aa8bf283e7192c0f9405b84f6016a549c61b166920de2b9883682db19bc0b648d189f62a4a305c62511a106f63058fb30379392e5178a0d14720e4c5144a8b84524ce2161c49701be2a2c1614e358b0e2cde0718b368e470bfc13f4397872e1c8a713c0f90cc537ee00b805902252f3648683b51351190e5e686431b41376e9108db09b87340413d8d110e6a077a6b6cdc306712ff671083d71ada3a94713487f90fe303a5b0c3d307b23e0a2afc55f0d710f761ee8b6102ee31ba5c7cddb190a05f45c7459f8b3e1ac4236907695932b2432e8bfc917337ec72b86591c210d862958bad0a4e011445c816c84030d841004d7b8ae618c492b4cb9975e35ec0b78cb89bdf0ea43ed4dbd86ee0ea26d4c53b207933fe7608a6899c30f8470a4c15a2d6305233bc66f0cea19dc07a4cc38a763e5206ec0dd04ca464a0dac1b5257532be2e98ab8891b046408b806709192ea66578ba902fa38d25e7cce102f62f3a182c0df060921a62938bad0cf621a2339c47b0ce52b5e56b8dbc976b04e409a8c588c27184c67f447f895648b423f923c975b19bc2934b7d976a330c6c34a9f99c22a7c7434989931225525afcbad16fa05dc0b98b5e96fb2df40be8c6c982b08fc6f7827e894730546d484a2988b35440b98c8081f7311407d4cd199a2253263cc029005631e2622c4af096631126aacd551b8d37be81c8ef9054d36ae87d8daa8f13110426e87891c9d16f62f185bc98fb00e401b8bea8bcb17946f74ad795ae31f25d9cd83197e05bc5d94361835e0d824acc9591c9537362e786529aab35540b88c868d270e6c3494c8f991e3732728c44122d9048608c811721160482727c4410a69392e12186331a02344430e4e3d9cb61454697426581ba099487b4cc382de330a570c06915c138ee6518b9b02de359a66fc147239926261a189888d270e4449e431f8d260c7a321c16f19bd0c7e321831e8e571cac7474e31a32a045c27d8e9e9c5f11743109118989b31344664d2b8a22145c695466d8232462c33680f49a8335046554e2d9a9636dc0bb8b849c5735346e0817318f9389e9878dc09adb33041ec8e2096f72dec6b5847b1ad9388630f83771f0537263148597046a190c71047f78136117c3fb4c4d813627ea1dcc02308550c7e0f583b9059a0d0c18f4ba195c63132210c5d5238210845d0466b949625bc510892514c6266491f8dc8873f1a0c1cf866a8fd325cc1cf88dc8e4708dc92987231e5e3aa43f44e259e222262710d13125611ea62b587a924a519ae2ca81c10cd536663428d989c0f073c8d54e03a6021ea63d48f128e7f254c97088be806b056c01a45e785a60c422ebceff09910ece1d5832389720c8a01ac3b3006907ce0f985e70bad103611c83b51c050fa61f4840c86472e7c35142d185a2407439f83229beb3b642164df38d0e2982693ce531ca2144c6934de7a07605a47e74dc9859a372269fc5130a2234fa6e4c69503d60ee47a08e909b87485419f4db989e2))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc76089dd0af6356a147c45f0ade059c2b181591aae0a3c67b87a70f561de43838f430bf20be41b686ad12761a14760866d058624d217cc15919ee1eac7a187070f4e1de46ab85630892117c35684b925c20be41b6c391251e0db42fb8ad085f322b476086a3114a0c1c161ca7b0fa50a3e0ac856f02ce355c2b184490ae61ab4161828f060a0e441db86b500c2354437e87550fb24a3c013809902764b7476082f912aa0fb43a786d30a9e282a17ccd511aae1a7c3518341065a0c9419583e3166635246238d53041a1b7a147c5631d823efc14742c3a5c2230481d92de851f117c47b89ab0c7e15ec0598f550a9d00460978011015102ae580873d064100462b7857303aa097400880ab259e158c21182c3051e0be44bd82b907762c041a187390eae0f8a17cc10d03aa097416190870e061c04394873925622c0479888ec851f0b0c356894312560ae404d83bb05f21adc79882c111c62e141478ec70c8e257a211c893113e0b0c1dd8b0106861ce43ab83e31e62108a055c563117e27944a982b901360b0c21881551e6241341608987170a0d0c0558ae11b5d10c604d862124c208d47988912802315bc2b981d504ba158c0ac84310022112422d85f90e021bf439c8f2f16023ccc9678ec112f1116e31182b91d823cc44a082c108b62382008c1d504ba004444685f90e021ce458092cf113500460ac81d504ba33dc3d587070bf23b04798888f10ee1354008443182b215bc2b981d50ac610c4224862305723b0479889dd0582241422dcac10aa5112622f809b0c523a3c3818aab0b1d10c60ac8ec11e6222dc6aa887c87eb40ec46543b3859e04341db919683133c5c86991f6815304bc0548188860b0e4496341898ade15cc0b38563031226a44fd89eb0722055c1db80611aa21bf41e885f9129240ec50141898ac6062452a8159147e33dc3d587070bf237d497089708313158c0c48a3113960e440ab83b71fe64c34165c2cf021a465a0c4c68502ce1ab42b181591aae0624970904b07160c1467b87ab0e0e3d0c2fc928f127e14141db8d53202a0b2c599869e860b26fc4ab83b707da35443a783d10da64c1c35184eb1d3d06260c484ef19ee1eac3838e8f089222bc81d8035114506264df88c3076e3fca054c12f031215cc2b780a913f507561d281d484bb0e8c88e825c8153158c4f584ef02b202a435b83a30d6a0e944a488b5021a17e415c87010dfa1ce47978b011a1215444bf89e308b639f428d8677058231ea054c9eb223a3ab40ea89fd116a097415c894903c2324c8ca8b41015204648e48dda85870e6c1ce889283ab44743198243203e0a0c0ea822580d208944ea425d9d5a0c120c4c12f0ae615bc2b182c3146206248a28a548313188462688cd073a0ae417c83a312ca043412f818914a21c0c3bc872904ba09640dc825307ea4b0217ccb89245e36c2161c5730ade158c2c782c305f228fc269845f02b233dc3d387ab0ef21c1c1d983a3074a120a1d9c15919ee1eac38387a705f2117c75685f90766056467b87ab0e0e37d217cc4d30d0a4514218914508be056467b87a70f561de438382f90746120e24184498bf2226217cc15919ee1eac38387a70ef2451422f8ead05f212dc2fc8e248863230c15c809b03622e121d9c63304864b847da8968860b1fe483842f9a07639aa161c4c3203e3aaa0a9c8cb25c22582046c5571e2e0232097c58f025e054c17c856d060a0ecc7f6835f0ada1abc85682c325be0f2c7d98fb70c1e15843378ec908910b0e3578fb31d2e4b7c307903b0ac20eac3378f9314ca0b0c34f43b39e624b3c7db835f215a04b4056430585f215b40a9858f025e3fb426185550766124450c8305086112266938d2b1c7910c6856812901b23fb47df8448860b03647d986c7086242b45d386010c220c34094830487670ecc9678f3101b23fb48568f0b08931124274845721ba07621d9cf310d5e3ecc36390ad100e1804308830d1d2e0ecc218c0e508611126072824b03b10c16927828111150be60a9812f0b1e0c14357856309ca15d4244849705f211240568dc70e2e193c5328e85075913962b1816708933cc46e343058aea163c0978fb30c2218047df86c702a63fb435784e709ca125c2188323060a0ecc8088f75179611242bd82b71241112615b891087670a0472c43058cda0464343806d0bde1fea120c6a710b245c20a9cec1025f29a41828a570ada2814520858f025e13cc56992a5089247d438b815314e225cc954839b18fe320c1d583fd1be639f20a9c4f302a642b427487e113a601a412041539d2a4c441d9412f860a295c2b68a051482163c526812f207625cc60692a9073632346448c7f0afa14441d583af144a3214271846d23ea3b9c641873524f104be526830514ae15b42c7812f144a42b42be812d193904be4ce83bb0b1e1384271812f0e920f444ed815325a504be1828a5708da26741dd8a4d023a15b45028a410b1e04bc26182c519ae33ec5b28d0307aa026c672851b11ba47d4317927919f9124692e8e56876703e47858fd90a7d090635881271e163afc00f8a650ac212e434381df193e0eba0a9c4c3058a4974120808502c603cc0a983ab050b23547278ae882a72e7c353815311ad09061d9924e825f138c2708e5710da2b1456690a5025e0f5433784fb10563e4c32880630646) (q (ReplayFast.packedGroup 6 0x160c69f8e7b0a2e351223ac05d008a00fc0208ce5172d044e02c8057002e005401f80410226029437584750fba02b23fdcb7703162d5a3e7cd9d0cba35ca375c0450082017429586eb0f9e4b4442680450082017429587cf0dd64b442be882e8f9f1f3c2bc857d10511f3e413857b1089044e02b8059008200fc00a80170fc215b402e805900ae06a42c5405d82261fe43e790db00ba01642a28e0d10e91f3e3e787f980b2015c00b8015007e01043f0c165035202b2089c47502251f3e84280048227016400b8113002a010401f80ad199a1f3c02b80a5048a15bc43547cf80b2015c0d487cf007e01040568ccd210a001441147dd82261aaa3e7c01500ae029401f804108ea1f3c5e1857f1bf609123e7c47500ae01742748041007e2f5c13a84d510611bae418857d109d1b7e0cb8cf08d57005c00a8163007e0104574837722a118e62b7855e8c1704d436f45c38c5a4ae223ac05708e916e613a903c89ef13cc358885888bb03fc6638162844715ec52b400d801a411422c8f2704461924949853b1f8614f48218ae300e6131c26491dd0c0e02dc4e2900b0cde170a006d0451e4e088c324929320f6003427b853d17410ed68228f2704460ed40918ae3051d10be01a8ebd10f10ece25c85b90cf90dae37583ab0ada158c349836b1f663efc1af86c71d82048431c8fd302aa0ec41d9893d137a26cc815890087673b047df8fed07661aac4b58947129e239c305859708ba2bea1d9c2cf05961f7451c436b8dd6158c349836b12b62704514815707650dae7f686eb07561a4c1b58ec1085e1f3c1d387e113651f3e7f68ec1085e1f3a3f0c4170afa394a217c0451cae10ba3e7c1571b0236246a785110b0236121b5c155232a00147f686eb075615b43498ec10d8e3efc1d8836b127a204c4d989bd134e004408684d50b0632fa1b5c6ab06d6253c4b588e7128e182c22e82390c422e2a1b5c563059e0dac3a587cf059628e23e7c2cf0d561f3c3eeca0d13d238bc48b47cf8d061f72375c7d31fda3b048b492d9085e1a4c3f08fb30c1e15643e7884d000a162c2c38f93161e1baa3f0c7d31fda3b048b492d9085e1a4c52587cf800a1f3c2c547d39ebe15723e7c5f107561222305c36b20d249fc30544bb8c7a117426a84ba8f831e0433e47a99d3e1a8a3b9ccdd21c61a7a305c92f0796239a1e0c7731276055c4aa87c112c2159c1e0874f0da640cc3d4897087831f044b08f2b12de182c35f838b0ee60f0449d47c192de4b444b8460b92de15bc3b9893b02ae1f3c4b3896f12c215cc4aa894519ee182c3d58f4307833cfc1e087c112e11f3e4b7868b0f9e3fa44a247cf8ee624ec0ab896f1d5a0e2c3e9896112aa33dc3d58f430f9e25c23e9c96f0ade3f823e7c773127649fc93e87c191ca0f2c49647a98af63b044a647a3832a063c6914797876e26a23abc68b1fd218ac2de8fe70bc63fbc96a8f9c8e930ca4293473f810a493a39ec0ad0e2e3dc239ac8d117c11cb62aa81648ddb03e480746df841e0c7454a46c98606456a1dcc44d195e174c1dc46778d463a4c705466d84f634046888d1c88af115c575464f892a3c32087c0eb21ae0bb40874629845e20d2313ce67146117fe2ff853b04c917fe29d83b48bab0f546a1416b82d6335428286ec8b833adc0d787968a7f3a447ab4525a04611843d1872c84eb14ec00242658022162a06ec0dd04ca09d2273cf8b1d9113961d28e9d03a90ed60208f9886d30ed46f88368871b0e3435582370572189a269c2b9056e21ec7df88b4884317540228420898745142e0903f074618ac6b0856f1cd512a64fa84a909863cc44cf44a993e6134c25489f089a7130c4cf89f325a227b435492c3078e413c1e58ec111621b1431c890713be414431189ef046a118436a85970bfd130e4f992d113da130c1e58ec1120e0dc44ef44c393e227cc96889ed06ce059c1db815d00024b746a844b780221642254c005103200040088685000a1a7c351822f0002241c15b93251ac2180431984a90d920b041e683772435125e6df83d707b236ba241ca9907c238aa22dc181249104463e08111263d11260348fdc8863055c0ac89ca8847458426486492669001e87480071f850fd673f8bc086db24344a489fd21fe22d2182d05b15610be61db83bb12e90bde2bc857b13010b962bc857b140d0b667658f8e851f19247f8913b084a41e427b8854825f0ae45a940a9856e2c8a008c12f0152004414742c3859e465a147c28f0ade059c2b986ad058626844f28157060a1ad44fb86a3060e29ec6348d53021a0bdc4a142c3851e15bc0b386ad0ac60b0c3558157060a0e441db8aaf0d6a3fcc96f8ec107960b6431082e501ea31a453d810d11c6252c11c863f0f9d0b9697083f485b3244c39f8a090c4208e431f82cf05b10b0e147856f0d5a26dc96f8ec1079626b447d82b701660b0c45392e1126e04344e386850d460c1c1a98c7b26522f52161c2b7073a08d43d4428f8ade059c14785730d5a158c0ac8d5705860be41828391076e1ad40308d510dfa17e494785051aa60db44a2869f0d462ccc229832505ca102a1b6c57323ea1ad41db81590d5a158c97082f71166401c3a786d30a9a163c68a852513e10bde34f86a305ee2cca17cc1590d5a2694342869f0d460c1c91b8a7b021a354c4998b331d360bdc75642c382b2) (ReplayFast.packedGroup 6 0x29020d6c1bf07fa06b410b87a50f1a08f210bd2ff037f06fc2ee81ad0ace05647838f330a9a278c4fa90450bbe27fa084c1bf035a04242d3823b0f16085c4f5823d89de159c58d421784761e2c0df81090b4e06b42d2821709de159458d421788be1774520856902b60fb43a786d31b720a4c51592cd042e28da11dc23d035a08ec129423d835a08f4129cea91e5e27ac73885fd05e1042612985fd02123cbc16189eb05e313bc2b392a6858704240d6823b047b3cbc934423b86ce151c2b483950c4d0426129823b047a17dc0d682cf037e1a043d886fd0e6e0b0c2d7851920620fec1fb88410ad2056c1ca82f505e20424083821b0d9629743674253835a0b3c340844309de13c451582530e6e29041ca82f1068236a451f444384a606b416193070ea239c2161c737059e27ac1ca8cba84a706b47548e70837f06b40df89eb04a622d482089970f71094e0df82c3140906fe0df81ad09de15943c987b90f220ff458d42178af60574507855109d6070a0dfc1ad0a8e290412c81be8387003489d41bf937e0e540ad8569059e189441e88410d02399c1db87b10dfa465c2d585ad030a042408383fb07ee06ec0df8095160506b64a48957035a1e4c27487b0835b25244ab81ad0f4e4bfa0d6c5a512ae19fc312856507fa117c404880d0f6e1de4818848120c2085c067844304a606b438986d903861e2c274cf2f25fd094e32a8956838713bc2b283fd0a1a04ec28441ad835a094c0e144c382b235ca141c2bf2411096605483a50c661afc054857303a908961218283223a08940ef40a984ba130c0548221259e2622054c4c304b202a41108a328153130c345862b1fc213a47f48683031241341ae8f31058202a43e390811b5d13a611084c3947e096451a84c309d218ac3428e0d031113a646184c312ae0e6415c84250d5238347f0875713d6158c51d845f1b9224640ac90631d1e262c382834307761d641f144c387463ab451a8259884a165427488c304b228fc25c83a31f2e27ac35484c312320e743fb42598572255c1cc81c1147e383442b8569013609640ac872a89d309741108f310b4a230448a89551ed63fb451b42219c1a3b04000880304ea004455c903d20ae0884274451b88c6146a378cbcf1cb91a0e845919f002113a6570917509d205342c845779d8226c2217c8ff120610bc76088f4885f23dc37888fb09de1a0c46f890104ea40ec47586f111f6383440192e111e623e426a8577085d1a0e13a86f111f6118434189011c1a000482b88f3002217742b284d51fc21ecc47e46f1a5a22402329c1610ff10b76710887f033a4c7a073d2e11626001c74e899b078228fc1c58b0123422fd2003c477000d03060b88dca800f15c400380c101ce3834970857305ba10c40b3919f0ca628fc2b38a548ca7463463a42dd800e0304073843102ce15cc70686ad1d3a3f842f582dd0c7305a42c542dd8c3e027c051921b0cb235720fac7ed0de2041439e40e78c661ab41d2824315ea194c751911d20aa12e434590a31d021afa060c0c101cd048e0bf924e81cf383458989d8818303049708e0d078103060038e0d01823b3c17380e706ce0f4c23385730c6638c451f810d0c723f4c5ee8a230166249a060c0070181039e1b3867881830b9c7068fe90ce215cc7f08e9d06ce059c3a18a130242204416e83d3102e039c54c8ecd01822bb2073c81106720cdc09181f503f6204c02b8ccf01ce027c05148179832498c8ed81a9066e115c2c642dd847e3a2c86c8b0d139a0b7402b474382ae0d9c0b382e7102e433474590d90e8604844e68afe902f0d9c1e986791b1d001e00382c2814331146e740819aa205c464040078c661ab46bd846301423a740408649013e028c1d284df0ae63834003843102ce23247f085ea800f205c7e88ec5000d21960f4866290c319444ca485d829a3b3490480d5157a4c0a161c63325c2280c4a48857228a4c941cd810d13521e5c2b181570585017602e92fc90b719c4933803090af27ac4f38857000a27a4000826490af27a44f388039f66180429d800100224c92212ca31084a28ba385c7310e15109622e8a2c876b109400683b50a550036212800c88ff200c23f445d800209d41324015802a11721d9c015076512de00a84b68e6b005439a4265802a0992248c01509210a3e00a828e802300540084855802a395a191c0150645214600a8b0e8bcb00542f2484f802a21a2426c01525ed0b5e00a82d6908b00545cf42bb802a0aea421c01523e520fe00a8b16906b00545714709802a1c22127c015049d05b600a816c8bb300542ec47cb802a1f2a418c015159d20be00a8acc880f00542034829802a2b12413c0152445208e00a8abe903300544684813802a2a323fcc01514d91f9600a91b88fc300544dc47dd802a21c220fc015083d1f5e00a88948dd7005443243f1802a0fc2355c01510c1145e00a885c88eb005442d4113802a215a039c0150fad017600a885480b300544284057802a20fa022c0150fc9010600a8ee4804b0054012403f802a01ca00bc4670c39005600b8113008a016402b8015000e02943fc8dfb007e06a4355403f82262f0c01f8041015a160c94040178226011401f804100b2015c00b801500ba3c0c3f0405d808a010402e852b109e011400a811300ae001c5e1805d0082208c421856b08ea))) (q (q (ReplayFast.packedGroup 6 0x8441068b2b15e61f5c0708ac6805f0544547802900a62c54099814300a22b9c01d804f16420c5c023859b0b32165c0f787210dc61c7c3b880a7044e06ac579802f163a110487886db14e60314065844714fe2c6485384ad083500be22780e5005d06ae09980a7044e0c5c2cd859700a22b9c0f786e302a22a3c0148053162a00ec0278b21008e3b7458e844f15022b1a053c3170b36165c0288ae703de1c743898053162a04cc0a1804f1642165456c81ab04a2071c2208445163a2cac20f822f15e6029c12a8a72838f0c5c2cd859700a22b9c0f785950266054439087ad0e3e2a3c0148053162a050c01d80470db6031438485e116550546099805115ce0c5c2cd85970b2a03c43bb903705ce2b6410590b280a7014c38b8a8e80a7013c590843d02660cb4588814300a22b9c18b859b0b32165c02987650eba1c7c3b481ef03e20844106828705162cac5798a7f15e2035c2268fdd16322acc20d816f095a289c539413380a22b9c0278b21062e166c2cb8b07041e07bc38e871b0e2e2a3c0998b15027310f40294133862e2c1c0288ae7041e166c2cb81ef0e3a013c59087210f5a02ec5958717151e3294389813315b2114c2db85b30046103a099c59b0b2a0bb40e340bb8b2e165410d84450bc1014e2cc85950a0a100a027ca6b028a1c5c02980bb15ce0cbc5838ca5009e086c10a82190cde03f428f8b2b15b22bcc22c8aeb1de2456c0d782630a8a0af42d885bd1e4102ee0298a6b041e082c10880bb160e2b64595851f06523ad422c82b28177083c1088b0724062caa029cac7062e166c2cb805115ce07bc39087710b32014c2878521164e2c641a585851639014e18b859b0b2e014457381ef0e3a00ec38b8a8f005229ac2cc85f1156603b405e86cc80a30cbc19a8b0707ae2c42027ca6b041e086c10a8ae716562b6419987c0809308341088af30f962caa023cac70176011c3768aa102663ffc54740478176011c5838139026a2a3c8048aa0808f2acc024804714d6166c2cc8053151e04ec0768b2100a2013c3e1813f8d9602f603d807914fe3a34539405182662a8409d8b21017629ac25c853e809f02ec8468b2b00a2013c2cb85950bc1014e05d805114d616642cb81ed0ed6014c550813f0eee143c25c82fb083a148c58c40538092011c028804f0262166c2cc8595026e03bc5908053017a1c4438c86cb0ea601ec03c8a7f14e603548f3847708022c5422890af07fe00fa029c0bb14d63f5c846805316560544115931c83db013c389918b017b166c2ca80bc8177013c2cd85970b2a0c5c05d8b21027604dc09e8a8f15422c1c1978ae703de1c743898777017b0b9c18180bc817702ec5508133151e04965358168817b071c56c40bb862e0124023804f0b3616642cb80bb14fe02f407480f901e22acc547807b02721b34583871d065e07bc57340bd862e01440278a6b0b3616642cb91432186143c28f8b19182610743b7871f03de049205dc051009e29ac2cc859701aa02f48a190c30a1e147c58c8c13083a1dbc38f80bb024b2b9c1978b070eee04e454740bd80a2013c098859b0b32165c0108019024a2c2407880bd050e2a3c2568139160e0cbc57381ed0e421dc420d8b19089618a441c40bb8b36165c0f681ef050e0c5c05d80191ead12066658c77031a319a234c17d0887332c62d819917b90e9e7248d23033230ba14dc29b09250e7e60e81991c350e6e62d816f16d90e5661e836786ce064c0c78bec86cf2fec0cc8cea86931df472141bf837e28d217ac5870b160bc68568644859b145c00886aa85870014132429389f60092148c64d1d61094e2c180108477297c7f08a688207040c0124217a23a077a057d08b233e163a003c547037e085c98b823b000e13bc2d2867f10de21cc49492a9056e0e6c0ac928f077a1c0c38086fd0e0a1cc43c68f2f0eb215342a883e30bfa0d1c1a48291015e4a6210bc1091c1a085a11ec21702123834003823b037e04343f482c123f60ebc004927a842f29a411d8109037e04342b3800701ce0b048fd8573243246546544007800e094c161829315ea0e9483191950b4a085c2f58547047606fc0848567021a434c2fc81e10e021e342b9823d1932169c67142c38212383412942178212094c31880070a360924356864b0c3a11a410b8e0d0527094c1ae9217047606fc0848567021a05642b98cb6842f192c12483c503fa3cd2003c5470862085c08482530c621ab411d81bf0b4a19fc00388af052626d423186510c3a08cc0e083990d1e1c9c3b3873915ba410484f92b68527085c08481bf0476094c00388af05261e9c92142938f6e2b7482083a713b2177486c81f31bf9001e35680071d5e25dc4da856705263422129c21713b6094c11d81bf144a0b0c83181550a8e4c5c7838d08858726740df8547262e3ccc149d06f0f49094e359823b037e13bc2d2867f021216543548eaf04a623744ce82cd0526299c56e8f530dc10a4e3598eaf11ba13bc2ca86a90526177482087b1228240a45264293859a1acc75788dd09de1aa48228a4d0d2a0e7a129ce65021108ee08489731c1a25c210bc21704760d9c1d48e9d021108ee10b81bf12e6208446e421786ce151c0b3815d037e04242b382170b520eac6c38973021a1a0c63742179c1a039a0dfc1091482383451f4109835a151c08489bf04b2) (ReplayFast.packedGroup 6 0x3f6c74189a324ce17ba077c4b9096103b6079881f104503a61928ca123b5037e81d8169114103466ff8e11051230c2066c4f907e501de0a6807681974b441b540c7826a043a040c0811b8902f67108cf48177006c252405980b2194a05ac21d0b810036006828e814f1acc4ac409d8afe094a049c2df003e03e46b6407d88c60b1a03dc807174d01e61338c4a80ef053c3e640758bae19c43e586a080e3155482d406987ba2df2032c3a7088605ec02bcbbf16a206645b6405582b2055c4e3405380a634bc6c4818d1c91014e3d18d7f033633a2026c1f30bca145c353401b80360134746804f8d661abc3588430809b006c55b8e8c805b12e4744401b803600b438b82b48097055c46740498a760d8201cc6b11d1100b627f801b95de187c00d8047031e31940b78b748037187c06a81a90262187c0a08cef18ea2e0401680eb0092047c37d879f029e190c0a68b5f02f62df401c804b0035012630f814f0c8605040248cee809701b410c82151ae2012c6af4039809a14d200dc1310c3e05046778c75170200b4075811f0df2013c01c814f0c8601b40bd8b7d004e2a5495591a9088210dc6d387471b36285c85b84c1098a0d1477a8feb23ea021c7db801b0032192c127404f8c3e05345af8c75170205ec5be806d009e357c025805187c248ea027c61f028233bc0a78643029a31d45c0802d01aa06e4188867b05a6369428988250a4e263417b8ec11321012e13591e2808f0354544402d8122041402384a5018e00b2023c105012205bc30f80d5062e0c240d48ecd02822d7c677831d0636358c5de82a503fd00b618b816f156e0414048861f094a00b4321858515de06644be819d19de2ef401d907f0a4214fc5af853b099212e4668402d820a02440b78317094a01dc01b861f0096013c016804719dd00b608280910c3e0c2490e813b02de00a40a0803b024e2a049048b5f0042378491d8219255600b47288da70dca14143a3840b217611dc1308d5e809f0eec5de404b8a1e0c5c08e907f19dd01262898da4808f06646d2404199be495201ecfa51d8a3a4c854915d238100ee03280691d9900be02b92a2805b04ec014844106c500ae8678862801700ac590803d00162a3c027802f1542011c5638583164e2c940cc818f0a0629fc5598041010a0d1458c402b8096013a005c125164200ac0058a728057013c0168b15092a0142005c03b15b2012401d8ad9160e002c8798ac6801700ac0168b15005e2a8401c859b0b32008407480f321762acc5958079001602ea024c303231500ee0168b15009e113c01d8213042a2bcc58380e5109900ee01e804700922cac222803b160e1064015802d162a013c227802f154200e402387a1019a03144268af2809300ac027802d162a00bc55080390b3616642cb8049160e2b1c07181471ffe32f45598ae701de01e49418b0a8093013c4288ac6808310dc8b38048805700b458a804f00522a3c0158ad9004e29cc0298b2101be12542cb8187089e00bc550848700e234542098b19008214a428a8d97108d014e06f844f029601c401f404f958e014c0278ab280a7014c5908581005a2c540298b2108a200bc5508a6b164e06640cd8a7f162203543b1914f054619443f9853307ce2cf2029c02f1542014c53f8199164d014e58e8ac7007a013c559804700a62a3c5358e8d14e61d8c256817d164a033c8a7802d162a1e24328847723ea38141f48ead0ae9013e017804f1541014e0178aa11ffe2acc027c18f164d00f6017803d154101262cc85970a2a1072016c5990b2a00b40248b21087a04e42008a8f08ee013c58e847b14e601460e28ac6809f012459085950b3200b421e84030a022c942c18ac68093012458e804b8b0a2b1a024c5990b2a00b40928a8f187e141c5928581158d00b656387650e3e00b4029805100922c842828a8f028e42fc0278ab280931d9438f80530eb61b9c3a9875d005a00bc5508039008e166c2cc8585163a012c06280e101aa036c02a8af314fe29cc02482190426027403b8ae7160e2b6412886cb0d9203ac547404b8b0a2c740a787650e3e014c3ae8769005a00bc550804b16321ba4593404b8ea61d940178aa10072011c2cb8595089602d410480550196034453f8af315e2012c5954053805e2a842cb843d087610fc2198b21163a2cac58c814f01c6115c428908915ce2c1c5858ad880a31c6c3c3875d0ed200b40178aa10072166c2cc859700a22a3c07586cb00ea014c559807b14e601dc04a809314fe1d8c256841b16320d1426e8b1c80f701443a986f3005e2a845478599005a1d7401c859b01d61b2c56a80531566011c5358e8d0e2a29fc75d814d160e0bb456c826d15e60864064805480a72a3c0178a6b02aa05bc03d8a7300fa29fa028c75d005a00bc550803914d6166c2cc90f301d203cc36580bd1565013e3ae802f154200e4535859b0b3203bc09f403d8a262c9a017cac7005e2a3c07890f2805f00bc563804f162a011c2cb907f0a1e00f43b5879907ca2c642908b21087a1414298403d805e2b1c3768ab301da013c58a802d0b3616642ca871b02722c842908b19007a10cc366840100f601e423b8a7f059229ca027c02f158e403c00c804f15664024547816f02e629cc9028b24809f00bc3768ac6807711143b680ba805f014457381330286014c58a802f0412)) (q (ReplayFast.packedGroup 6 0x10e469440958ae63f8441b4083919a15e4463406f854a46ba02dc03700963f843568b1300b6020c30f81690232045c03785ed24c600842078e2d0cb237a46ec85011bc9020e02d804b1626123431886bf010600740518eb90906486a041c05b00962c4c24686ad0c621ae433880371fc2020c1c480950c1e026424a80bb2436031c32c80a10bd6191c8fd40c78c9617ac32c80a081770a5416040a19bd2217c6ec40999fc22e342c8409596261ab4625858c810718c47f086ad0c22186c62584a12456164202dc6310d7e2c4c025837700b6147437b8a99092d016e02591951626012c3188bfd0d7d00de01388570ae2012c01388570c621afc12c83a90096009c42b8fcd084a09640ac81670c621ae433886bf1fc200dc92a919f0106262402d83e1147e3b041e5907d14162fdc0598914810748741848b5f04e235942fa86591af9016e90480e102821d1414c833a806f012c12c842502b2059c01388571f9a1ab401b805b060e291a02dc259084a05640b386ad0c3e3a341f083d91a9a35441ae832d015900de025802710ae3f34212825902b2059c31886b90d7e1ab46a582710c3e1ddc1838119022e3534832801f10b62622013c04b1fc21ab423b80130c661afc9928095004e3a341388277006e016c78680db243a495430181a9014a104c0a080830abe10942b4815917fe35c46af8d9318ea35e46d08cef019210f4063405b8b1a00dc00986330d7e009c13484770d5a308c0de860f0abe10942b4921e806f004c31986bf004e09dc13886ad1d1a025412884771fc215ac02d8c8b181e36dc63c8dad0216043401b80c9042602646ea92c91c1e164204cc3fd07f2072202dc56b002618cc35f802704e20254992847700963f8490e92550c06104c65883e11c51009e00986330d7e0e9404c8b9102ce025435c92d10142016c6608b61047e009c13f405b88ee004c3198fe10d7e0e9404c925d0822016c2da40a1802618cc35c866f0d7e0e9404c81671f7211dc5c88309243a469417885870ab2044c64f40999fc2012c0098633264a025430f925516be11dc90e841306121afc1d280a1013202ec3a340999fc2004c31993250d7e0e9404a804b0c3e0c2490e925516be028404c80bb8ad23f1c21240999fc2004c31993250d7e0e9404a804b0c3e0c2490e925516be028405d80990c8604f421e83c11eb226ec1a3879d02ae23c45c040a188ee104c2b58f7d0e8e0264321850518ea055c4e7409988ee104c30f858502260f84416409580961ab48cf863880b7004c31986bf08ee0e940b386b90cde3ee40eb82f4804f1ff410340138026009c02d858b002615ac2b4842525a202543428a3e812b004c2b58569004e026c02d84250d72181c780804b0d7a0ea48458095017a187c8de8b6503362e5204ac4770ad215ac21291b71f8d016e04d85690ad610947e3856b0ad21094968805b009636f490e8fe108ee104c840920b012a2ee45ce847907c22eec2e48baa812b0f641eb882d0b922e6202dcd61147d009e00985690ad603bc212401388ee012c7f080a10122026c1e18027002648748cf84131efa230400088c28027009c05080950122026c02d837906ee11dc7f0921d08261ab490580990d0a19f4083882d07b2004a083c0e30b0a05b204cd20b013611dc7f0921d08260c241e185f501320964077d2d1118502661fe8e1f0cb239d202dc4771fc2012c90e84130612078c1e18d6124aa482c2fa805b0fb609641fe8e3f07b6393204ac04b1bde059a013c0a10136009c04a809100963f848ca80bd01320ef41dd887d113a0f2c4614099878611dc1fe8dd507ae383c89284131b82415c53c4095809602840488094804f0284048804b004e025600d861f0eee3de2013c04b1b323f84050809b0786024423b925d172207846d684110b6a375454383fb07fa0fdc76f8db70426026c04a8099004e22448ca87ef0376322c08388a8814311dc02580a117263aac08a865d1bb902867f0908124160c2490e8ba30cb219745e88bc70bea1614428903c809703bc25c86b90c0e4bbc1d1931909323f8435680a10786047c02591690d863c0407888af118e037c1db88a3023a1564461841110561a32025c0a125de0e8c24c81670096043c077856b0ad21092087c01b023e4bbc1d184991fc22ffc0928d71021e17b490480f119b63632092c6590cba0f846d38d9b1af221446ac411f8932028425c86b90d86236a050c0ef09721ae497783a30572049c15c80ef25de0e2c1d184991fc21ab40508167021e03c406f8431023e272c4bb856907763632087c4b9263212649778275021d028604d84b90d72181c977838b07464c6424c8fe10d5a1b0c78080f101be04944e18977077604748419009058a37e4050412787161b0c4ec812582ae047a02ac055138e047e1db82370dae401a077c0ef2632126426984b90d72181c97783a31fc2047c2548f0102ce280c21880f1225e1e5c6b483592412354208fc0ef2632280c08f80ef2632126425c86b90c121804977838b07463f8435680f101be26a445a897f0f2e055c7b6811d0d2a1d3c168870d03ca4bb40cf411f81de4c6424c84d325de0e8c7f086ad05822f3450189a907a6055c06f8db31ad225fc3768167254a343c08e84a8821f00042dc859106023aac0d88cc081e31ab41e883d305a60d44441903b02d2) (ReplayFast.packedGroup 6 0x48741c185750076213c29383af06ea13d431a8093259603a40a480c309662892074c2b7125100ce01980d19b1619745e44041925202cc5124033a43a284c5aa84c90bba1a6402086b320c60b6c73e8a7707723ebc1f785e30b9e00cc91e861b070e0e2c683914523f6020c57e809b169501065aa869914261bd468386ad0d7629dc1d4846f008219441e98ac880831a643568a771c1a132490e84cd1886217454985e30ba60f4c848833e8073003c0d480e301aa487418487e506ca482406880411dd2048401c86ad0d66183430b86af0f6a1a4c2668a13165103462c380f716a902d60008b05264a161c37a80b480270eac3498068801f0c241b280d1002605ec0d480e3243a1f9490480e9001d05ee29d869b060903a678b80e906f20dec419921d0127161c205840f0ae6126c3438859075e09fc3df869e801f004c86980d106120d94074837706f61bbc90481a901c6045406a921d0fca05ec2c0800f0ae636ac87d83af107e18d454880930b7a077a007c56306ee1b1c869837b071620cc0aa85750d0a07545f0825918e21adc34f83f10c3a4bd432585d1001e061c0c186fd1e5e33dc48641838306043443b8e8f11c1061e440890911c6097c48e400fa3f6003c0868969047a25920bdc5870a761a6c08441359cd2066461d401381a248241848365022a48743f281a901aa038c37780e906f20ddc00986c7106604d42aa8ca114822ce40868972828720545a48c2705dd04d6377858701ee202a009c6c70d0a4514706856f0e6a152c99280130dea04bc25489e30afa3502074c16702860eaa068c11524120c241b2921d0fca06a406a80e3026a03440b386ef1066049407480f70aaa161a0a1c56f1b31034608a920906120d9490e87e5035203540718135065600ec3778af5078e050c07b805f01a23ab47068d61082615bc12c92270132234c0a8c1990297306c32e8c3081a3225c04c892901a219742e2414381c61bbc092413f973605f4651413da1de1ffc09cc56d1e2e103a09ac6ef024a03dc2c3869910661b1c09a81670aaa32847618065064e0a9c33c4135906607a48998e7d0aaa42d2092cb39167605ec45c411586120d6a088c1670ec602146e940ef9c76029e32e8bb2813f053433040798486029c1c382e30cf619c4414924521ea017c06d8ecd061206a490e814f00f21a8c0778635013e20fc24e827d004a459409e84650b9e35d2077c0a700f2407c414857480f3090c053838700be036c0d4814f06123b34338924521ea1b0403c81df086a1a8c063cfb314d101e612180a7070e19c402f86b3248a036c0d4814f0d8219ec16d82e3201e149c90e83091d1a3b3441490f50c5e09f42c380790d46031c04f84df092a00948ab916508ca192c3238dcc818f0bd476080c6814f017c077921d0222036c54486b304863c340d4814f022a191c1488f8f1e623ddc58985a11ffe203c184837d23b204947c0856d014e05b427c81cf0be6103c49c8135131238e41ef8e08826b48fc65841259ffe203c359807f02ca04f408088590cd5045e17284248223090c02f8f0d01de036c0d4814f162616847ff830915120df4088833b15ea203c8ec8ef10402365c53441118d66090c02f8f0d01b606a40a7811523b23be4088411589163a042c3411180be3c340778b130b423ffc40783d50c6a146c06d81a9029e4874544824323b21acc7468ecb14d2330c353816d00ee16dc7c08a13026a2902077c05f070a400403f8f0d0cf60b8c7c08164818f15d44fc8d071789029e30981251f0101c66c883c080bf017c08b80711052057c053853b241d029e02f80711052029c2c091b10aaa045c3598dbb013a19745e08bd71cfe0df407740a784f644e46808d11014e090c69a8115022e017c03888290ab245a433d881f024a13cc2a081af0396145c67a858501aa290450280330ad62a946fb407180be04541218d35014e44e409c80710b0a16040634071822e017c2a18139048609ec89c80a71a6a0454038813f0b1a1f840e98110827f090c69a80a70ae904e60538115022e017c099c53b1a0d01c603880b58a76284a038c0710afe02d486a8814816b16043f8407180e202d4063ca051c1e11f205ac5850fe101c635990910d360e1c33e853b20b5017e0998d111a02099402f8243227209ec8488381070e3b3406a84cd243a1f2436e8117022a029c35980711de245f409e930300464a9401981391422164c24440718b0e340413d86dd212212e40e6835107aa4c0c8af915d016a16ec0388ca080bf031c02f413d8612085a063c133022e0454121827b1a6a029c6888d0122721a9c2eb8f930b0e08a41c3921d0bde201c8cf85751d4e031c2669311229e011c57a813b92e629344ce92a90686047462b40c784f63bc42c38575233e34049719303018e04e65208929016625cc2c99024826b164c4694133822e04cc35385c904c904ce13d8d11022e0994428809d0d463e4c3fe85592239049e5a68bd902f630a2092cea70ff215548b4411f9c6e347c0cc8c28822f04540538a68822b34047d9410f996a116c927410b86160c4c16987608183356c060873c80872dfc66480d7008504260b3905b1cf903be77691590cda11246e140c9821227f2063c56f144902ee720840b089e161a051ca05148229342768a6081430f4c1e8865124ce0cec0378c428133)))) (q (q (q (ReplayFast.packedGroup 6 0x62c6904133a1161a0c8cf858a825f02742c541298c2218043918280824f147c609412183d21cb44034119989246dc0924115a33e303207dc9f725a2280a077c10d02ae0dba074d2e10781034e0ab82ca819b0044780403f86760d341a7803e818b0034840806c816b206473e4033829a00ca053c80709220eca038d0db08da1ac42b6862d229a3e0475080d309be129c8b4807f0202102474384070bd2091c7a4406d8282029c0a0814d00da02d45b48b4716ee06545b68acb00e102d60c7818d029a2ebc5ab8bbf00da2b2c1f08ba4814f062c0c98b7680e30f845b34013896612bc61b400d8066482490e830903521f9406a80e30002004c08c8097014e15cc2b780b5001a1ad435b80710be6306407480c5231a485c52a815918d903160fe8aa716d501c65aa816700e2096205acead18320492053c0e31fc23064405400d8002004c9048033243a06a418487e501aa038c08c80970ae615bc35a86b7018a158c35680b5019a0c2490e800d0be62d52006d217014e0f845118149001a064c0cc8a7719cd02d640a8c19016a03a680881671e460622062c0c5019b40440b390d31e2e3c8c12c91f7183201c2062c7c7018a47ec1d28430818b19746bb40b587c2362a053c9271cda295204bc001002629a2045c367033606740ca8be480a3425419c403d833a066c5f8403997fe06646774013861248740d480e3241200047f685f30fca00e408c80128073000490481a901c648741848fed0be620543f280390dde1ddc464818f169100e67f685f316aa049418686c680274b445aa812520221b1a000c1a9243a0c243f280332412004c0008119007616047d986c7036600e41868093011500e63e9803880771a8c35386871fda4bd2009c1190076004c0d480e301aa031490e83090fca00cc9048051007a40f4049403d816a025c01e80a7024e38dc0cc8d1e814f086460d8e170332343204bcbb5195a38ca01ec0b5045a029c01e8441012e39540cc8c30816b1bb4077403d998631f429b879b091200f4469851318b2141469240a79c260f8471940a3827e3852049c89700be1a4a028c1a901c600ec2c3803300763e4c3539209243a0c240d487e50026014481e86a30d0e17541d583af0486035460a830d25ea3b2c3c08a91193e1d7a032cd8b07c232e2028c03b00660144032903d006600ec00981a901c6035490e83090fca482468383ab075e090c35385d7225e3e5470586770d0e1bb44b6857521f6136c1c14065806600ec02886a70bae004c0d480d5241215bc1d583af00ca3e5470584f70dda25b497a83831d960f52032c0510ade00cc009812d02750146049803b802606a407180d5243a0c243f280332412160408c805100ca0f441ea86b30492028c1d7830d06e62d5473f803b0aba45a427d860f08e6327c15581af0049028e1e8805f112e022e5d48ce107c204fa03ec6f1198a05f45db406580a214ec80d807d1a8601940ce819b0b262faa03ec0510a76160490e87b507560ebc6a1807d011620bc01d408b8a5e36d41bc840b0116016440585dd0d2e0fac051408ba0b639fc405407d836601f47518a1280a314ec2c08e0d1ac236649928027228a180430486f50952278c0288377055a15f40978d4080a302d457740138352038c06a921d06121f94019920900261ab43428e0d1b52337c3518a770b0235846cc802720d60f148a2812f06ee02d46c54013823206a406a921d06121f940199209002620cc02880a70b0215d42eb86a71f2631442ab885925ea033409480f90b9e25b419b830d01d2058c04583d281d31bac02f8636819b1a9c2eb8cd30672499c4b681fb07a6033402c40a7806648240d4921d06121f94009805101c60354049853b1b6a02ec0538423084e2814520847d0ad603ec51240a782121a5c40540938352038c2c3405181c6035490e80a70126014491e40a790661a1c31681e906324ae486988428127038c06a809301c6035490e8041027a014479d8f9f25ea059c24f8f8081270c2490e80a708ce15b46678092814f04f486981df1522024e1d7889702950146870813921f5004e0d480e301aa487418487e500664824009803b0b021a9c35186870aea4bd402890fb0ffe48f479d804101d20522028c6a70cee42a42f48e8b142601047bd403b95de04cc2c3403996be27e402840138072004c77782db10520ebc35888550aba156c30384730cde13ec53b8025036a0cea01cc0e301aa16042b68c5101260482019d209243a0c240d48365022a1f9406a80e3001e00e42c0918b007600cc8a68855160a102c05381218292362c502819316f5029e58285810076024e053906301d100ee90e83cb0d8e41347d98ec100023fb401d86010c220eac3498f8f085a0a0471d84890f1d00ce2c080e301aa487401988110126067c0c381ab0d5a1a1470692cd02422ccc0c1867924a106ae1d586930862359a0c3c0d501c6024c0c38573014f0eac34980a6830f15d42c080d501c600cc0cf8093102248743568685259a04845998183030d067e33d8748830f19e432e8c9683071a1415381fd23f20cbc7c792f500ba31c2090c68501aa487401d832b07a6048435d83a910c20b62090c6011811024e06880330b021acc83182db01261a147069145259a096459991fb0292064c6358d6f0a0a35aa049c03305b6418c35980d10b02) (ReplayFast.packedGroup 6 0x31464a819b18a503168a39127093d029e64d8f4f1955005e2b7802713c615bc01388b50096252402e8063002e029c4ff4063916a24341b6872520a1005e12482b10c96005c4bf80ab1291005e3568631002d01760628ead00ba18ac81f838b1fc215bc2b9856300c610c404189a913f61e5c03082b9200e002c3aa874f07c6044e36983410a9a36a425440838136188c15c9261030a08dc37e92711395018e02e92e11fc215bc46680c51d5a0174315903f25c20e2c7f0809d0ade15cc2b186ad09de22bc45a815b24ee00d4983888911461eac3838167076e16fc3ec932d251e08cc04888bd020a1944031861d08d6209c4088083179603d600585812075031602e92e1118618ac02e903f137e3f842b988570ade109415c839680bb01747f085730c561a2c2b78ead075209640c48683013a15bc2b9856301ea2594626810d018903d60ac8113021a22644a480f51d1d044e0ac8c73246e19749058c6a80bb3f842b785731d5a0e9402e89a9139624fc21889bf0bf203d682e8cf680bb3ab41d2838b1fc215cc2b1805d10ae1e5c069894880bb18840ab8fe10ade3ab41d281670d060e2c04e85630d161ab41db805d084a255c313845f265a3c7c16786fd141e1d3c3ec86d301224c1c6dc84eb1456070c51d911912323104031846b10620f4451f8af901d300cc6d4405d876e055c7f0856f1d5a0e940b38683071602742b1868b05962594277927700c24cb401a88e90dfa254449887d900ba0244408895d0af22f2c00580e78b0200cc351405d9c0e0172062c0c518d242045ad40c5818a1cf43f18b5c819720640fb8558800747d42058d1500d6000a063c00b0d0a012c0638033001a053c35140c780961a1435980f51c1a031c1109200818f012c0138fe11c1a322c086894304420322022c2231449007e00f801903d20112054c09d096e2c7c00240a78d12460456e409594e2007202dc01d0585015690e83090be5002e053800b0a8e15bc013857101f5002e0658095014e002c52a81590af634cc50193150ae6001c11d400b8572094402a857b01ce002c02d8fe10d1618ac2b98f3103120b04261405b8af60ae402d85950bf6165c3328a5902b21b1479883b10a4a248a02dc0e70af6188c2a983c1057209440ac8d33018e15cc02d80a92416467c8fe40c79f7e242a005c3c10732188c12883a91d5a002c06340e78af6118431e84ad00964c542b1809d1ce646ec0ac81670cce2de46ce405585720e74073931513ee46ec02a40e785720f0407380e913ee009c2b18f311c06247a074c3c104a23fa42b9805b0d161094184920b233e293c08681e303823242073c39d04a201541d48e9d13ed032e04a863d014e03a408980cb14aa232c21280e709ca271a073c3c107220b3c1f6874b0e722c04179899307c20f2c48f80b306d1032e05392d10ade236c07380ca82270b9c025856f02a503a62a380e925c2012c98a809d116605648dd8167265903a62a3811301d2236c27289d882270f041db815d20d21d3c36992870a9e158c01b40e98a8e03a47df888509ca10ba074c54701d213944d789ba81d3151c4568e6d0ace0962063c4610c7a154c7df842f071a248a04ac095018e295406380a70ae215bc065c0271405031e04a80a725a23b0450a40958a8e029c0658a23012a280c06389d909ca02a427791bb01d21bf47978159246503a62fc83c0818f029c1db815d018e1d3c3698cf7147d032e06585771d8205741db8fbf121e282c11c80e911764b8452d83c081d305741db838f200e4afc3a689e10e523fa498a868f0d160f040e08a1a81973fb42a384e5259e3cc45c18ec1117628744c1890f046a0c7c12e83c0818f401c83480e911b5029e5348fbf14d21dd453480a70afa15ec5258a53003a29c496780ca814f249405983bd1f6229a40538a4b1f66191c53180c70f0a1b54206828d13ae07ac9678998818f29a47d9864714c602cc25d8a0121b6294c77b86570c820dc44cc92cf13ad029e49280b3077a3ec4534850f014e38644cc80c702261ccc38681a4822702cc25f828d082a397c0f2902e818f02cc1de877f0f0a1d0438786d50642069c828840d0782055446c924513ad029e49283bd0c7e143c5348ec1144202cc06386471cbe298c34880a70efe1e143de86d50b9a10340f289d7209a0f1c16d87e6814f02cc31f84bd097e195c39787bd0fbd02960898526812f03543b18d9e811f09dc8db401d812e427486d801d012e4a9429e858125b2023c502804b0019023e0138a68803b067c04b90db04ca46c400e809d18463a640478244803b067c13291b10a72025c95290db0b1a15bc2ab801d23ce27448db807f014a492c0a1824b014e3fb493983c0814f029c4e48fa6814f383c16b85ea803b16342b78097254a33fc0cf858d0ade09948d88539012e4a9486d84f30d6229a47df86c71fda3f4c2968429003a1244053837706ba280456b8bd709aa33420cfceef0ade0d7c04b92a514d1025e0cf856f030e06ac0a084f30ac211cc35880a7012d06ae86d819f0ade13cc0c390a506be1584239809d20121ac458f80a7140a06ac26a8a24835729041e0810d190d067e86d8e991dde1bb48d985891e15061e37691b304c9060e0258d9882931a14356853f1d7e0504132413f873e343a09ecb35072a1b7c600413b831e064c5f84139985a)) (q (ReplayFast.packedGroup 6 0xb4c25c86b1030a220c609835120760f4c741833b09f611640b492670fea37b42f7419f8a7602040198f9282ab3714603819d1b95037e06f924e819b14ec06641358a760042094ca2b148a06b452440df980a0bac92540cb8972061205ac2190d8e0eec1de83b703e203a40d590630d8e0edc1ec80e9077a07c415882db0252158c05a80df00021f9c0f281350196020a09ac569033e06940c18b3f026a062205ac6c70d0e02d40e480c882530b6c35981290d0e216405a8155030b445c81d812709cd0556000905a82531b1c0e082db0d8e037c00087e715ea058c1588129030604d40c48635033e06940eb8393082e020c751856d053a2fcc71140df8d663bb406f412985b60554363815d0d02067c0eb863b025206140d280018a76000413241858a1e28f42e541298c7618943dd87bd0f5e1bfc3ea8795225a0612085ce8d03ee299427f838b1d1a042c251808501e605942c684c10ab2207c2c5410b89fe05a4008405f8b8e017a04fc2c510564292043c66315ed01ce0c1856b0191015e114824c807704047c0402d80e6021c030803b00e616040a7853b005a015c00640878a82018201dc08700760aa403c40878076021c1d08032810f027c29d802d0a821a6c0398581029e021c02bc351100200d402b409f80c201ce0a792090076053c0068ebb02523eca01dc58500761a742a080730216089c0a787e50a7600b410b809f05fe049210ac57d034900ee0a781a900c21b1c01d8d948217042c29d821504331b1c03042158a7600ec030410b8216405c2c2869d0a8200b42c0814f00e600341ab82148217085c0168061259e0c2492a81bf0215085e1a88032842b1f94405405786120f3c83f87e5020611a402b4213898a41f2108c60d0c322a5a0fcc3d1054a0cea000c0330002050402841358d662bd47578162820704d469b408d81aa0d8203bc687097219c433782650b0e03848cf90e704160524077824904d609cc75281a9028201dc32581f91cee11cc238808d0205083e34384b904ca01dc184921d06b61212106c4b90cde07342b0420b837e201c0b1413ba5ca00142c34039978a04ec01c407b981e01ec0fa42098d8e14ec10440af815e41f4008420980760992087c0ad06ee043a103c0e121cd01ee0c98d58809b01340d2402d855e035406d80e30b02207c7ff855b233e423c016807b0c0a070c0f68bc4840300ec36341ff84d6058a0fec5051a7907ee4038555105d07de6768dca808b1ac414983b2800f001c02241f3800e2842049c0070125074600381d083e3001c49441ef800e164a0f6c0071a0d07ae0038e4a83c7001c44b41df800e1a4a0ebc00714dd0756003823083a7001c41d41cf800e0e0a0e6c0070619072e00392a88393001c98b41c7800e4c6a0e2c007110d070e00389f88383001c53041bf800e0eb20dec007131d06ee00389208373001c48d41b7800e212a0dac007109106ce0038a428363001c47741af800e26120d5c0071339069e0038a1e834b001c526419f800e299a0c4c0071449060e0038a0482f3001c46e4163800e0eba0aec00712e5056e003895a82a7001c5144149800e0eaa0a1c66123de06da099c2e30049044e0bc886519e903ee39f816281e309bc14a40ef800e15d2074c00713b500ee0738fed1d823efc07783cd001640ec90e830901d23e3c18a803a81df039c7f68ec1259e48740748f8f00ce3c2480740e9a43a2a247c740e78a76002a064c0071481031e91a805a818b001c4884041800e0102057cfb720fa1642053c2db078a0ce2041c00714ad00b601680ae81032cb40064061800e29a202ec59d18550136003811d1339012e29d903a806b0eec5ef4027828a3b2200bc08113a22352009ce63002630e425a8e60800f002c22e800b1c1a00d400b805d0192005c01a805d0d0a009c073809d0096117c2b484b70a5e001c0df89691492043433f85790a15012e0748b1e806b012c2b1931525c2005c2a391bb086200d445789bf13520e740414035802e151c970804b237610c42b1805d07220edc03086fd251e04140268ff3006a230a026c04b0ac6005c2a392e1262a46ec1c880610eaa0edc21888b50572214c1f1874f0226002a01ac4ef257e00d41e188a3103a06e456f88da802f013400b8a54809b0134062801700960974053858120760f440b38685006e05240d480d505f20e52053c6ad0d0a029c25b853b0a863b24026801700ba031412e80f102ce3042062c017009a1094706805d14a225944fd825f1199013605380170d5a4b8431984e502ce002c342932501ce3e1458f804d07a63b24608404d801618cc992805d002e029c97086851c1a039c00885411c1e2c7c7c284e50d5a08fc15d804d09ce031465387e304fd031634286ad1e8a089c8be8ae50b4501360058633264a017400b80a725c21a1407380110a823e1415d823f163e139435690d509ce329c3f1827f1de22a2c0268b0d016e0efa053c017013a109406381830015018e3d483d0806f053435140178ade009c00b8633264a15c450140178ade017401b8027009615c44a488b513fa005c07789a8802f01742b780270ae227f401b80170ade012c02e801d1fa2032c03189e2802f15bc013804b0ae2252445a810d0382029c00b84a8814f15bc01385710096017435692811f7204cc3ed8dbd0cde134c07d84e7014e) (ReplayFast.packedGroup 6 0x840ca8193031e2aa40238a828043006455a819b033a2a740238a7c8033006435886af0d6604740f681d1157500661328019015a0084073901a8043047400c8aed015a0cd401d802b00aa009c2c6845500f605149078d31004203f4741855b080a070c8748a1303e9009e013801915da02b42b6809d0e7a04140058e831891009e00c80ad007600ac02a80268077051401d402781de027400c80ad00820474013920f09921bd491e8021089618447434041828a00ac01dc4b900763b22013c09d00321cf408280ad15da047480d81ed20c601045e580c11d06096c5e04019803205a413240198032039c0978019163e002a00cce8d004e044400c810b182200ac1b9800b00860a5c66c40439822187c00885410a86015466c83d50086035c87240198222009c7468a650056058c005824300b61634008901b241e3a0c02a9063003203f43e8877b214a07b440a41119d1a027430f405d9cf2070a02dcc1100b60e22013c0271d1a187a013c4b90022009c7468111182215b4008809d00163364624854100b90446008800503da2f2a081c80509720cc419a821080a7014c862408b811604f207fc0cf2495010652a815900823002069c3b1017a1ddc08740cf824632d205fd23500f1017e1bb86b31d1a017a052c2a92412051c407405d95e20a7c83240518f8a073480180f309723a7c2f3403b8972049c29f402b80a20174019802b172204ec01d8309001a0f4c1e681411fda080c669800a807700ac02e80a502221bbc0b3814903be00340a080bf1e1a00ec33140bf80fa02fc067819905f9033e5ed817d169d02fe61981991a59029602e813b00a20ec4015925d02ce158c2aa809d017e48242e3814903be0c2490e8141191e0294213848901a6033c0a940d39f7e270a067c0d302b502fe7df80bf00ba04ec0ef81490056059c006814124ba15b490e840b013a38143b186ef091214ac0f980c90132052c0cc816a817f00ac02e8167013a01442aa813b0066497490e800d028202fc0678c8f0a4e109a067d33301fe07e205fc2011fda10aa01ec103007a313c0cb8d4680a300ac02e86ef006649740b3814903be4874006813b0d8e04c40a0811300e23c3420580510b0619a40644051895a033c33c80350ca22b0c028833d017d033e7248e471c8a348c5d88e430a260d240674113805601740a481df001a05043b180fb816a0e9a02ec05d029200ac0ef883302aa4ccc7e28e8d01e60a1202ec149005620cc0ef805d1c4e3a34927405d80ba00ac0b3814901f633d408981df106604cc92785c7266603fc0088f81013a002c73f8118826700ac0a480fb0265017607d802b00ba0524099ccf5002204748de405d829200ac0ef816701f6493c2e3827b1a024ccc67a8557172220cc099805d04ae196c3fe81e8826708a404e8d3a81f7077c0a4802b0eee03cc07d411382ce20cc3378555022504b64558d0480a705340ce8be6805700ac09981df0292014c05086af0259028608e81ec80a700ac0ef8dca8057077c02980a1029200ac904814101d22fe40c78bea81d3064c0cc8ce88057077c0a480a1005603a40c98d670b0619746c140e983be0524029802b0b06052a050c1df0142014c0ef8149186a062c697806982820032029c02b0b0200cc0ef800b1f2601a402980a182923622029c033005616040058f9300a641f404b8fbf033e284a029c053006600ac06a85810016175c7608583061248740cf8a89014101a603490a51d8210c2034d07d012e3efc218402b801600cc09d8f930ab600cc09d86a70bba077c0a4800d033e161c0a38069005603a476086691fda07aa09dc14f0019014e0ef8149001a050402940e981d203240ab8d871b0a140c63741379c3a197468c41338d6204540a481df14ca3a34060812d99da1a943bb8e8d14c904762ff800a81cb134412b84c6818f015496f4081812a13cc04080cc815307c402ac6c700aa3b0405440c585c204ca02acf3100aa4b3c063405b85b64be202ac05501ca1b1c76092cf01520d7c02d8fb3105200147f6885506124874300860f041a002c34f86a30bde00cc17f84ce80ab039435986c7078e0ddc1be8ec10152057c00e805b000a3fb403c8309243a43cc84082f10b0e04942aa8b4500a902a61e480e5038602a40dd80a9018a4b3c0d8857b1ce605643d5870f034206e4104800a81cb002c07286c7078e04ec08e805a81cb3b040548f3104124b3c0d880c503760564230857b03721cec8a440b3878e0b6c0e740af9a3635cc0c58c248153002c760828704ea02bc05480b3056e0394096857d184904b60058ec1050e1b1c13a80af015202cc15b80e5184208241e383b1037a06dc0da8c0320fe2fa409b811d183e135426c84d7095214dc09d81e703660a3438581a2823b09d40d68fed041d039610390e701ca12da054c00b1d8208240f982b700163b0436383c7050e069c05481c1023a06ba054cec1041204b483f9065015207546db41c18d8e0f1c13a8ec104123fb4132820f0ee6081c6898d170a22346a0d3c2b7001609d476082090d8e0f1c143805b018e3fb483f8205035e342c0d34037829e00da01fc2d3007d024e1c58092835b161459b414d833642aa09dc56d0275007e358801e801f053400740cf819e19ca038c56d00e211fa078c6b107423bb492280790aae1fac0789234830b))) (q (q (ReplayFast.packedGroup 6 0x3b4122400f800e46f413240038016001c00a800f11060054007801b0a82000c04e84e30da2211424f40038006003c5e080031fea11b4066801b0a8604ac00a91b10a823b0400b82d5003e2e1c64780b70599005e095803507a2007c00b82bb037d005600d8003002a150c23680cd20a6003c2a08ec1003a00840138b48804300ac3c18a75003e092464782bb053e058c1c0401f87aa124c00c401d803600742aa8003002a150c23680cd0056414c0af8161001e0b6c73e84210d360cec0138b49043e3d3401880230845007600a80030b190056015815f02c2003c00d8543013a1f848b486d10fba127c00a802506a6050a007c01b0a82150c00e802b003e0274007916900b1007e2368003019a006c34b86b10a8600740158ec90a8216342aa88c51cfe0df400c8e8d16fe009c0498cf8803b11b400d8697003e46c400180cd003a16342aa880726664974211401d803602743f086d10cf6268a00dc00304c9003e271883515d6015a001c01d0006027427084e302da1b42001c0030056001c92e8b91001e0214022400f800600ac04a8007003a49748b084c90c2219242cf842b00d63f92001c46d010200ec2b18007003a1554184921d0036001c2f8801d00e23c347ff8ec1034a013400780030041006e3588c130066006a01dc01d0da219bc71a401d8a7616048b4801c80370b6c23686b10d4e3e4c42c85ef2622206c32485f10036039201cc02d0b0d00de015906b014e073405f4027806e046c9528ec1009a001c015811b254a0b6c0138039039a00643f3833905360d4c1aa8265106a03dc5e040399d8203249128006806f001c8ca802b023600cc01b82db20d60cec01380a7001a073403380bf0532456c0e282e8806f3b0408d92a50099009e760815c80370cec05383b8801f319c0e5903b0035000e03885f11ffe060c04d800302f2351463181cb01e2009c0054003819201c42f88fff08da1444030800f22d21b44632800303f9003e04e856d0306026c0bc800f01e2009a007c5f11ffe003c0e586a718c2317c854847b18b9009e0158185003500865bb8b7516e62d642b6851116e247d45b78505019100762c2814f2202108a00dc01d013e002c06481ab009a06941dd80ab02ba12e400d81f107aa48d415b8d0e8037487400d80372201006e647809d020e1b4200cc05322a1001e00d8027031e065400c8309000e027401c80211d1a011c27f80d5035201b40b7839b18c22b2c32e8c5480730064003809d0036009c0c78193004200e4045803f241248d40a382a117a60374024403980760064003858120fe00e4005403b8032001c2c0809d0036009c0c78193007600fc5d6800b055244ba01dc019000e1604005803b007340ec034400780320c2490e801b004e001c02182011dde00e454080e70b0d00e601c85490105010e013801b00861f4c94080408087010c02a81d0800f009c00d801901aa20940038c17008501260b78b4680870564041403f97de19745f440278032009c0a092090e2e487418486450fca0342013c01b004e00840458e8d007e00640b784ff090100fe5bb818d177d009e00d80210032009c01f8e8d01aa06a40ba806c807f009c00d801902e205d43fd86150085009e01f80190612487400d8021004e1fec06d86150fca3b34021813902e600e4247804f1a5e09e402483e1015d013e24780db031630d413c83e1184a01261508271057d009e01f8019003602440b78027013a010c0a39209001a02bc1f08139060204da021cbe30316319a01fc0190612008474684ff079e2b2c032402780362bbc0bb87170071006e0058027003600fc3e740278036009c00c809d0b0a02e46d28da318ee140c064403f8036009c00c920b24120aa491a91c900ea05040a38aa3007e0f4401a8d8e807f49141c3815d03fe2bfa013c01b00320c2490e8055005612e400581ad08ea1f3a00dc01b018e009c00d8019001600ec04583d5007e07b48a680c9030615ac01c809d191e010610a8188807f0074024853b01c6161c04180ef0af63acc0c4403b803200840a08ebf097201a2013c00b0036031c00c80d50352053c1e780471f26023401381ec800f001c063803a800f006406a88250352053c2c38047040214ac26280068077006406a882503d9006e00c921d0612006c540802100d200fc01d8586807f03d400c401b8086006407a804300b6006406a81a9029e209460b80211d1a010490e801b03da00fc295804f054a084c044925880b7010c01c80210032013c8a6805b040248e408b81d50afa071a02dc2d3097207b400384df0cbe161a027c1c30fa601ca021c019004200ac05982db0086013c02d914d00de01cc01c406f8016160400680331f26090202dc02b00160064059819f03d9013e021806f0056418c059804f00b501be0b181e301d22fe202dc02b01660064005805b076a19247588083027600cc2bc8d970251016e01580b3000d013e0158019022a003483280a9056e072c635404380560b6c83180b30082006418480d5079e41f40d4814f00160cec03783b503da3e4c01340418032022c1e7804120d600aa020c01901160f3c7754027a14a025a010c04f1576008435886af0032009c59881ec804f1abc35983d1005619d490481a901aa040c53e81991539008600c8021165e2aec0c8818d150a011c55640218032) (ReplayFast.packedGroup 5 0x74042900d1fa6000c0b2810101e6082c67a40218016001c00d883300020f1457a80cb02c50076003801b0002008400e802321961bda00ec0070036001400e40218e2e1634003801b0002484c0104023821e006200ec01d00422d0c00c924b06ee033a010c2dd19e900760008085201a059405e80f9002d004e378807d02fe06045b140018016000400d8af5017e001c00d8243000243ac009800500be00745a08021002204d48de81090d36037c0ae402181a62d0c07f401d800e00044198de68027001c0008f7700250006005801d0002001c00d83770be20e84019906a803b000400d8007000a0ddc13291bd02f641aa000c04b0056001c1bb80008037004c0034017a63e066c096401586ee2e4492e802b008a4042007c00f002a00ac00b82db0dda0b8c07d800520e5005e0158fd520020b0200ac0a5002700140b3400f81c23b34157800f101e0c3c65292dd0995003e0058309266200ac1bf837d01c22a242e3923500260a840074013800a3c5c0708ecd0b8e2a2408f802b2412053c157921d00aa0a6401b8f951426109c61a8e531c02396c6628d2f091210dc01480eb0c160c740588980801f0014869802b10663abc007861d044a0fc442c400f800a181c37a805d013a30cc69681991cb9001600b802b0972001c5c8925d001e487400580051f0215b427d8045035a021a002c00f00060bc490e8015000e005c92e8427005612e400580130d8e001496f801b0d45004e0078f0d0972000c3b186b1031200742c085552076018c01a8012803f04340ae401d800645a405d81830312085423e401780aa000c0c48007001e000c00b82f102c21ac400e8033007212e4090401d803a001c0078fff0006005c178805506ee0df418781ef030603240ae84d50bb5007602a801700e6001c0078fff00060bc400a85f10ec6002c01e858103f61a8c0f781830192057407d84d5021a01dc06183e11965005e007921d0612002c7c0856d0cde06b400b80390bb21a8a00dc007001e1ac47668e9f01c6155401c4015801e002c04a80692549003e08e82c3001e001c00180d9096e005485391b100822ba200ac00f000e021400a8b9124ba011401540179f0215b42e188670955005600383790006003c06c84b71f923f2c35880150aaa0fd46ca4015800e000c00780d9096e3f2403590a722d2109c00a8b8f263e13f42578188802b46c4003400f8586003c00c80ad00061ac413280150ada15548d880410016005c1be83771cfe2ba44e881d8802f00640158c1310010056132800f003202b4358801706ee00543e284fb1f02023c028401784ca003c05691b1001e03fa00ac0ad1722)) (q (ReplayFast.packedGroup 4 0xc00a81ef001d005602a807903c6076c04c801d02b9004e90e800d0b02002c00980d50645004e00582d50972001400390d3243a0c2400686b30006004c40780a506260d6403c81dd0fca049465087bf03d200bc0774013800a015400390d300021bb4184838b20220e841bd920b153602d48fd813e801b001400180010b1a161c09d802d029e002c13a853b0106032400d800720fe159c407910106ee00f2001c003000a001c78b809d0026137c05d801b243a02e400086ed00aa038c2c2800b001a05b429381ec80270054001801b0172000400386ed00aa001404e8763010603240c485670af600f41bb8012802b000c00d921d0172038c002800700021bb402a8585013a1c54786864f0016419c0b685271426003600280830192159c54f400384ca0274000801b000e061c8d886b30006005c05e4003800e3a3403f8019002a03fa000c00700063ffc0038001001620cc006816303a6032a006c007001a000400187150016006c57a8fcf0506078c0e280a2801b000c184800b000e006c9678001013a00142c090d32076058c006803300d21bbc0f181db15ea0afc0ae914f013200760a88ada8007002c003801b259e0b6c41980010006001409a801121a607b48d8905b0212304c42c820b0d36078c0f08adb02b9000e00380010042) (ReplayFast.packedGroup 3 0x600040058007217e3ffc7c240018036001402a80090142001c00683770002061c0028f17001201543598ae900fe3a340b2924b020203241d9801e801b00040038187000a3c5c006800900220154359800300320214005811d018a05940f681011bbe39fc32b8dea801301540028003000e0c2478b90d3002600cc007914f0ec602143288c0b018a00547ea805f0b8e078c0ed800912c6057200ac007000a003c00086ed001a160402a838b2022002c046800500020052007c0130002001c3768055000a003c1c590110016067c00ac0b503da013469c400f802600cc002800721a60004376830900aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26886 : (runProg 6 (evenMask 217) (s26886,get4 s26886 0) p26886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h32 h56 h64 h78 h79 h96 h106 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u56 (R u32 Z3273 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 Z3282 32) 56) 64)
  have good : Claims4 f s26886 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4252 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R (R Z5705 u60 60) u62 62),Z966,Z966⟩,⟨Z1735,(R Z6929 u111 111),Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R Z7594 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z5065,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,Z6066,Z1126,Z1126⟩,⟨Z1945,(R Z7073 u16 16),Z1945,Z1945⟩,⟨(R u57 Z2955 57),(R Z7837 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5233 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,Z6474,Z1326,Z1326⟩,⟨Z2147,(R Z7196 u16 16),Z2147,Z2147⟩,Z3454⟩,⟨⟨(R u14 Z672 14),Z5455,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1495,Z6775,Z1495,Z1495⟩,⟨(R u112 Z2493 112),Z7355,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4510 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z5750 u60 60) u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,Z6977,Z1803,Z1803⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7667,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z270,Z5096,Z270,Z270⟩,⟨Z1164,Z6193,Z1164,Z1164⟩,⟨Z1971,Z7107,Z1971,Z1971⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z523,(R Z5290 u62 62),Z523,Z523⟩,⟨Z1364,Z6549,Z1364,Z1364⟩,⟨Z2224,(R Z7245 u111 111),Z2224,Z2224⟩,Z3506⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z5524,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1531,Z6823,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7388,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4587 u63 63) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5788 u62 62) u63 63) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z7010,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),Z7723,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z5154 u60 60) u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6301 u16 16),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2007,Z7132,Z2007,Z2007⟩,Z3209⟩,⟨⟨(R u68 Z577 68),Z5352,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z6662 u111 111),Z1394,Z1394⟩,⟨(R u112 Z2285 112),Z7278,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3575⟩,⟨⟨Z882,(R Z5557 u62 62),Z882,Z882⟩,⟨(R u15 Z1565 15),Z6859,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2609,(R Z7440 u16 16),Z2609,Z2609⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4692 u63 63),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1102,(R (R Z5862 u62 62) u63 63),Z1102,Z1102⟩,⟨(R u53 Z1885 53),Z7047,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2917 57),Z7776,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),Z5196,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z6394,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2061 112),(R Z7167 u111 111),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3357⟩,⟨⟨Z645,(R Z5394 u60 60),Z645,Z645⟩,⟨Z1444,Z6738,Z1444,Z1444⟩,⟨(R Z2347 u111 111),(R Z7317 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3635⟩,⟨⟨Z915,(R Z5660 u60 60),Z915,Z915⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6897,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R Z2690 u60 60),(R Z7477 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4309 u63 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,(R Z5709 u106 106),Z970,Z970⟩,⟨Z1750,(R Z6937 u16 16),Z1750,Z1750⟩,⟨(R u117 Z2741 117),Z7641,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z5072 u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,Z6102,Z1135,Z1135⟩,⟨Z1952,(R Z7077 u16 16),Z1952,Z1952⟩,(R u121 Z2976 121)⟩,⟨⟨(R u14 Z452 14),Z5250,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1334,Z6494,Z1334,Z1334⟩,⟨Z2157,(R Z7200 u16 16),Z2157,Z2157⟩,Z3462⟩,⟨⟨(R (R u14 Z678 14) u16 16),(R (R Z5470 u60 60) u106 106),(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨Z1499,(R Z6783 u16 16),Z1499,Z1499⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7359 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4524,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5759 u62 62) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,Z6982,Z1814,Z1814⟩,⟨(R u53 Z2763 53),Z7678,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),Z5109,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1177,Z6200,Z1177,Z1177⟩,⟨Z1975,Z7114,Z1975,Z1975⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z541 u79 79),(R (R Z5312 u62 62) u63 63),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1370,(R Z6560 u111 111),Z1370,Z1370⟩,⟨(R Z2239 u123 123),Z7251,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3531⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5531 u63 63),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6829,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2580,(R Z7400 u16 16),Z2580,Z2580⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4613 u62 62),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R Z5806 u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),Z7023,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2844 117),(R Z7738 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z340 4),Z5166,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6314 u16 16),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2025 u111 111),Z7141,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u68 Z586 68),(R Z5362 u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1406 32),(R Z6716 u16 16),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2299,(R Z7294 u16 16),Z2299,Z2299⟩,Z3591⟩,⟨⟨Z890,(R Z5564 u62 62),Z890,Z890⟩,⟨Z1594,(R Z6871 u111 111),Z1594,Z1594⟩,⟨Z2634,(R Z7449 u16 16),Z2634,Z2634⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4722 u60 60) u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,(R (R (R Z5872 u60 60) u62 62) u63 63),Z1110,Z1110⟩,⟨(R u117 Z1907 117),(R Z7053 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),(R Z7791 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R Z5207 u63 63),Z387,Z387⟩,⟨Z1299,Z6410,Z1299,Z1299⟩,⟨(R Z2079 u120 120),Z7178,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3385⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5407 u63 63),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1469,Z6753,Z1469,Z1469⟩,⟨(R u14 Z2357 14),Z7334,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3642⟩,⟨⟨Z926,(R (R Z5670 u62 62) u106 106),Z926,Z926⟩,⟨(R u65 Z1692 65),Z6905,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2706,(R Z7484 u16 16),Z2706,Z2706⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4414 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z5723 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R (R Z6943 u16 16) u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2745 117),Z7646,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z5078 u106 106),Z228,Z228⟩,⟨Z1153,Z6130,Z1153,Z1153⟩,⟨Z1961,Z7083,Z1961,Z1961⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z487 u78 78),(R Z5266 u62 62),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,Z6533,Z1338,Z1338⟩,⟨Z2194,Z7230,Z2194,Z2194⟩,Z3488⟩,⟨⟨(R u15 Z719 15),(R Z5480 u63 63),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z6787 u16 16),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7371,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4552 u63 63),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,(R (R Z5767 u63 63) u106 106),Z1018,Z1018⟩,⟨Z1818,Z6995,Z1818,Z1818⟩,⟨(R u117 Z2787 117),Z7691,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z290 15),Z5129,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1181,(R Z6234 u16 16),Z1181,Z1181⟩,⟨Z1984,Z7120,Z1984,Z1984⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z546,(R Z5326 u63 63),Z546,Z546⟩,⟨Z1379,Z6594,Z1379,Z1379⟩,⟨(R Z2264 u48 48),Z7255,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3540⟩,⟨⟨(R u65 Z843 65),(R Z5539 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,Z6839,Z1553,Z1553⟩,⟨Z2599,(R Z7424 u16 16),Z2599,Z2599⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4626,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R Z5827 u63 63),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z7038 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2848 117),Z7749,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z5180 u60 60),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R Z6338 u16 16) u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2029 u111 111),Z7152,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3333⟩,⟨⟨(R u68 Z592 68),(R Z5372 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1424,Z6722,Z1424,Z1424⟩,⟨Z2320,(R Z7298 u16 16),Z2320,Z2320⟩,Z3596⟩,⟨⟨Z899,(R Z5578 u60 60),Z899,Z899⟩,⟨(R (R Z1602 u79 79) u96 96),Z6879,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2646,(R (R Z7458 u16 16) u111 111),Z2646,Z2646⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4730 u62 62) u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,Z5986,Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z7060,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2934 121),Z7806,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5221 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1310,Z6450,Z1310,Z1310⟩,⟨(R u57 Z2095 57),(R Z7185 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3418⟩,⟨⟨(R u14 Z658 14),(R (R Z5416 u60 60) u63 63),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1473,Z6757,Z1473,Z1473⟩,⟨Z2382,Z7339,Z2382,Z2382⟩,Z3651⟩,⟨⟨Z943,(R Z5677 u60 60),Z943,Z943⟩,⟨(R u65 Z1703 65),Z6913,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2716,Z7508,Z2716,Z2716⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4480,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z5731 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z6965,Z1787,Z1787⟩,⟨(R u117 Z2750 117),Z7650,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z243 14),(R Z5087 u63 63),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1160,(R Z6158 u111 111),Z1160,Z1160⟩,⟨Z1966,Z7091,Z1966,Z1966⟩,Z3093⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5276 u63 63) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1343,Z6541,Z1343,Z1343⟩,⟨Z2210,Z7234,Z2210,Z2210⟩,Z3496⟩,⟨⟨(R u15 Z723 15),(R (R Z5506 u60 60) u62 62),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1511 32),Z6818,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7380 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4570 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5781 u62 62) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),Z7003,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,Z7695,Z2806,Z2806⟩⟩,⟨⟨Z323,Z5142,Z323,Z323⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z6282 u111 111),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2000,(R Z7125 u111 111),Z2000,Z2000⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z560 4),Z5335,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1390 u123 123),Z6622,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u112 Z2273 112),(R Z7262 u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3566⟩,⟨⟨Z864,(R Z5546 u106 106),Z864,Z864⟩,⟨(R u32 Z1558 32),Z6848,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2605,(R (R Z7431 u16 16) u111 111),Z2605,Z2605⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4673,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1097,(R Z5854 u60 60),Z1097,Z1097⟩,⟨(R u68 Z1864 68),Z7043,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u64 (R u56 Z2877 56) 64),Z7759,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5190 u60 60) u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z6361,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u56 Z2040 56),Z7159,(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z3351⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5387 u60 60),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1436,Z6731,Z1436,Z1436⟩,⟨(R Z2342 u111 111),(R Z7303 u16 16),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3618⟩,⟨⟨Z908,(R (R Z5585 u60 60) u63 63),Z908,Z908⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6890,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2663 u123 123),(R Z7466 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5059,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1122,Z6010,Z1122,Z1122⟩,⟨Z1935,(R Z7068 u16 16),Z1935,Z1935⟩,⟨(R u121 Z2943 121),Z7821,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5226,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z6458,Z1316,Z1316⟩,⟨(R u121 Z2126 121),(R Z7192 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427⟩,⟨⟨(R u14 Z662 14),Z5443,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1479,(R Z6764 u16 16),Z1479,Z1479⟩,⟨(R u15 Z2414 15),Z7349,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3675⟩,⟨⟨Z956,(R Z5685 u62 62),Z956,Z956⟩,⟨Z1723,Z6922,Z1723,Z1723⟩,⟨(R u53 Z2729 53),Z7568,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4293,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z967,(R (R Z5706 u60 60) u63 63),Z967,Z967⟩,⟨Z1736,(R Z6934 u16 16),Z1736,Z1736⟩,⟨(R u117 Z2738 117),Z7612,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z5067,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,Z6068,Z1127,Z1127⟩,⟨Z1948,(R Z7074 u16 16),Z1948,Z1948⟩,⟨(R u57 Z2956 57),Z7838,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z436,(R Z5234 u63 63),Z436,Z436⟩,⟨Z1328,(R Z6482 u111 111),Z1328,Z1328⟩,⟨Z2149,(R Z7197 u16 16),Z2149,Z2149⟩,Z3455⟩,⟨⟨(R (R u14 Z675 14) u16 16),(R Z5461 u60 60),(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨Z1496,(R Z6776 u111 111),Z1496,Z1496⟩,⟨(R u112 Z2495 112),Z7356,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4512 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z5751 u60 60) u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,Z6978,Z1805,Z1805⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7669,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R Z275 u78 78),(R Z5101 u63 63),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1169,Z6194,Z1169,Z1169⟩,⟨Z1972,Z7108,Z1972,Z1972⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨Z529,(R Z5300 u60 60),Z529,Z529⟩,⟨Z1367,Z6550,Z1367,Z1367⟩,⟨Z2230,Z7248,Z2230,Z2230⟩,Z3527⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z5527,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1533,Z6825,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7389 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4588 u63 63) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5794 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R Z7013 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),Z7733,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z5156 u63 63) u106 106),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1231 u120 120),(R Z6302 u16 16),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2009,Z7133,Z2009,Z2009⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R u68 Z580 68),Z5355,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),Z6666,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2287 112),Z7281,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3577⟩,⟨⟨Z885,(R Z5558 u63 63),Z885,Z885⟩,⟨(R u15 Z1567 15),(R Z6860 u111 111),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2611,(R (R Z7441 u16 16) u111 111),Z2611,Z2611⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4701 u62 62),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,(R (R Z5866 u60 60) u62 62),Z1103,Z1103⟩,⟨(R u117 Z1900 117),Z7048,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2918 57),(R Z7779 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z378 68),Z5200,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z6402,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2065 112),Z7168,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3359⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5395 u62 62),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1445 u96 96),(R Z6745 u111 111),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2348,Z7328,Z2348,Z2348⟩,Z3637⟩,⟨⟨Z916,(R Z5662 u63 63),Z916,Z916⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z6898 u111 111),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2694,(R (R Z7480 u16 16) u111 111),Z2694,Z2694⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4310 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R Z5714 u60 60) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R Z6940 u16 16),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2742 117),Z7643,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z5074,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R Z6110 u16 16),Z1146,Z1146⟩,⟨Z1954,(R Z7078 u16 16),Z1954,Z1954⟩,(R u121 Z2977 121)⟩,⟨⟨(R u14 Z453 14),(R Z5255 u60 60),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1335,Z6498,Z1335,Z1335⟩,⟨Z2159,Z7215,Z2159,Z2159⟩,Z3464⟩,⟨⟨(R u15 Z716 15),(R (R Z5472 u63 63) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1500,(R Z6784 u16 16),Z1500,Z1500⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7364,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4530,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5760 u63 63) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z6986,Z1815,Z1815⟩,⟨(R u117 Z2784 117),(R Z7682 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z280 u78 78),Z5110,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1178,Z6202,Z1178,Z1178⟩,⟨Z1976,(R Z7115 u111 111),Z1976,Z1976⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z543,Z5319,Z543,Z543⟩,⟨Z1372,Z6561,Z1372,Z1372⟩,⟨(R (R Z2240 u111 111) u123 123),Z7252,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3533⟩,⟨⟨(R u1 Z814 1),(R Z5532 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6830,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2581,(R Z7401 u16 16),Z2581,Z2581⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4615 u62 62),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R (R Z5814 u60 60) u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z7025,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2845 117),Z7743,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z5169 u60 60),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R Z6318 u16 16),Z1235,Z1235⟩,⟨Z2026,(R Z7142 u111 111),Z2026,Z2026⟩,Z3317⟩,⟨⟨(R u68 Z587 68),Z5365,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u60 60),Z6719,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2316,(R Z7295 u16 16),Z2316,Z2316⟩,Z3593⟩,⟨⟨Z891,(R Z5565 u63 63),Z891,Z891⟩,⟨Z1597,Z6872,Z1597,Z1597⟩,⟨Z2635,(R (R Z7450 u16 16) u111 111),Z2635,Z2635⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4724 u60 60) u62 62),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z5914,Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z7056,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2929 57),Z7797,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),Z5208,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z6414,Z1300,Z1300⟩,⟨Z2083,Z7179,Z2083,Z2083⟩,Z3412⟩,⟨⟨(R Z650 u78 78),(R Z5410 u62 62),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1470,Z6754,Z1470,Z1470⟩,⟨(R u14 Z2366 14),Z7335,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3644⟩,⟨⟨Z935,(R (R Z5671 u63 63) u106 106),Z935,Z935⟩,⟨(R u65 Z1694 65),Z6907,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2713 u120 120),(R (R Z7486 u16 16) u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R Z5724 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),(R Z6944 u16 16),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2747 117),Z7647,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z230 14),Z5080,(R u14 Z230 14),(R u14 Z230 14)⟩,⟨Z1154,Z6138,Z1154,Z1154⟩,⟨Z1962,Z7085,Z1962,Z1962⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5269 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1339,Z6534,Z1339,Z1339⟩,⟨Z2196,Z7231,Z2196,Z2196⟩,Z3489⟩,⟨⟨(R u15 Z720 15),(R Z5485 u60 60),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1505,(R Z6789 u16 16),Z1505,Z1505⟩,⟨Z2507,Z7373,Z2507,Z2507⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4554 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z5776 u60 60) u106 106),Z1023,Z1023⟩,⟨(R u4 Z1822 4),Z6997,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),Z7692,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z5135 u60 60),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1184 32),Z6253,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1986,Z7122,Z1986,Z1986⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z548 4),Z5328,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,Z6606,Z1381,Z1381⟩,⟨(R Z2266 u60 60),Z7257,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3542⟩,⟨⟨(R u65 Z845 65),(R Z5540 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1554 32),Z6842,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2600,(R Z7425 u16 16),Z2600,Z2600⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4629,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1082,(R (R Z5835 u60 60) u62 62),Z1082,Z1082⟩,⟨(R u68 Z1860 68),Z7039,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2857 u120 120),(R Z7751 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5181 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R (R Z6340 u16 16) u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,Z7154,Z2030,Z2030⟩,Z3337⟩,⟨⟨Z595,(R Z5374 u106 106),Z595,Z595⟩,⟨Z1429,Z6725,Z1429,Z1429⟩,⟨Z2321,(R Z7299 u16 16),Z2321,Z2321⟩,Z3613⟩,⟨⟨Z901,(R Z5579 u62 62),Z901,Z901⟩,⟨(R (R Z1603 u79 79) u96 96),Z6884,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2649,(R Z7462 u16 16),Z2649,Z2649⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4731 u62 62) u63 63),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,Z5989,Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z7062,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2939 121),(R Z7812 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5223,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,Z6453,Z1311,Z1311⟩,⟨(R u121 Z2121 121),(R Z7189 u16 16),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3420⟩,⟨⟨(R u14 Z659 14),(R (R Z5417 u62 62) u63 63),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1474,Z6759,Z1474,Z1474⟩,⟨(R u112 Z2388 112),(R Z7340 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3671⟩,⟨⟨Z950,(R Z5678 u62 62),Z950,Z950⟩,⟨Z1706,(R Z6914 u111 111),Z1706,Z1706⟩,⟨(R Z2717 u120 120),Z7516,(R Z2717 u120 120),(R Z2717 u120 120)⟩,(R Z4178 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z5740 u60 60),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,Z6972,Z1788,Z1788⟩,⟨(R u117 Z2751 117),(R Z7657 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z248 14),Z5090,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1161,Z6162,Z1161,Z1161⟩,⟨Z1967,(R Z7092 u111 111),Z1967,Z1967⟩,Z3094⟩,⟨⟨Z493,(R Z5283 u62 62),Z493,Z493⟩,⟨Z1347,Z6542,Z1347,Z1347⟩,⟨Z2215,(R Z7235 u111 111),Z2215,Z2215⟩,Z3498⟩,⟨⟨(R u15 Z724 15),(R (R Z5507 u60 60) u63 63),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z6819,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7384,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4578 u60 60) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5782 u63 63) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),Z7005,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7702 u111 111),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R Z328 u79 79),(R Z5145 u60 60),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1209,(R Z6284 u111 111),Z1209,Z1209⟩,⟨Z2001,Z7128,Z2001,Z2001⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z561 4),(R Z5337 u60 60),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1391 u123 123),Z6630,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u112 Z2274 112),Z7266,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3570⟩,⟨⟨Z873,(R (R Z5548 u60 60) u106 106),Z873,Z873⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6850,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2606,(R Z7432 u16 16),Z2606,Z2606⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4682 u60 60),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R Z5856 u63 63),Z1098,Z1098⟩,⟨Z1871,Z7044,Z1871,Z1871⟩,⟨(R u56 Z2878 56),(R Z7760 u111 111),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5191 u60 60) u63 63),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),Z6370,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2046 56),(R Z7160 u111 111),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3352⟩,⟨⟨(R u14 Z609 14),(R Z5388 u62 62),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1441 u96 96),Z6732,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2344 u111 111),(R (R Z7304 u16 16) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3620⟩,⟨⟨Z911,(R (R Z5586 u62 62) u63 63),Z911,Z911⟩,⟨(R u32 Z1617 32),Z6891,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2665 u123 123),(R Z7470 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5061,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,Z6022,Z1123,Z1123⟩,⟨Z1937,(R Z7070 u16 16),Z1937,Z1937⟩,⟨(R u121 Z2944 121),Z7823,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5227,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z6462,Z1317,Z1317⟩,⟨(R u121 Z2128 121),(R Z7193 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430⟩,⟨⟨(R u14 Z669 14),Z5446,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1481,Z6767,Z1481,Z1481⟩,⟨(R u15 Z2416 15),(R Z7350 u111 111),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3677⟩,⟨⟨Z958,(R Z5686 u63 63),Z958,Z958⟩,⟨Z1724,Z6923,Z1724,Z1724⟩,⟨(R u53 Z2732 53),(R Z7575 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4242 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4302 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,(R (R Z5707 u62 62) u63 63),Z968,Z968⟩,⟨Z1738,(R Z6935 u16 16),Z1738,Z1738⟩,⟨(R u117 Z2739 117),Z7633,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z5070 u60 60),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,(R Z6092 u111 111),Z1128,Z1128⟩,⟨Z1949,(R Z7075 u16 16),Z1949,Z1949⟩,⟨(R u121 Z2973 121),(R Z7840 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z440,(R Z5248 u106 106),Z440,Z440⟩,⟨Z1329,Z6486,Z1329,Z1329⟩,⟨Z2151,(R Z7198 u16 16),Z2151,Z2151⟩,Z3456⟩,⟨⟨(R (R u14 Z676 14) u16 16),(R Z5462 u62 62),(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨Z1497,(R Z6781 u16 16),Z1497,Z1497⟩,⟨(R u112 Z2498 112),Z7357,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4514 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R Z5752 u62 62) u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,(R Z6979 u111 111),Z1808,Z1808⟩,⟨(R u53 Z2759 53),Z7674,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),Z5104,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,Z6196,Z1172,Z1172⟩,⟨Z1973,Z7109,Z1973,Z1973⟩,(R Z3102 u123 123)⟩,⟨⟨Z535,(R (R Z5310 u60 60) u62 62),Z535,Z535⟩,⟨Z1368,Z6553,Z1368,Z1368⟩,⟨(R (R Z2236 u111 111) u123 123),Z7249,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3528⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z5529 u60 60),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨Z1535,(R Z6826 u111 111),Z1535,Z1535⟩,⟨Z2560,(R Z7392 u111 111),Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4592,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5795 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z7018,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2822 53),Z7735,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z5159,Z334,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6306 u16 16),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2010,(R Z7134 u111 111),Z2010,Z2010⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u68 Z581 68),(R Z5360 u60 60),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1396,Z6694,Z1396,Z1396⟩,⟨(R Z2292 u106 106),Z7283,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3586⟩,⟨⟨Z887,Z5561,Z887,Z887⟩,⟨Z1590,Z6865,Z1590,Z1590⟩,⟨Z2613,(R Z7444 u16 16),Z2613,Z2613⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4702 u62 62),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z5867 u60 60) u63 63),Z1105,Z1105⟩,⟨(R u117 Z1903 117),Z7049,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),Z7783,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z5205 u60 60),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1282,Z6406,Z1282,Z1282⟩,⟨(R u112 Z2067 112),(R Z7173 u16 16),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3373⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5396 u63 63),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1446 u96 96),(R Z6749 u16 16),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2353,Z7332,Z2353,Z2353⟩,Z3639⟩,⟨⟨Z917,(R Z5664 u106 106),Z917,Z917⟩,⟨(R u1 Z1663 1),Z6901,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,(R Z7481 u16 16),Z2700,Z2700⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4311 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z5715 u62 62) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z6941 u16 16),Z1761,Z1761⟩,⟨(R u117 Z2743 117),Z7644,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z5076,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1150,Z6122,Z1150,Z1150⟩,⟨Z1957,(R (R Z7079 u16 16) u111 111),Z1957,Z1957⟩,(R u121 Z2979 121)⟩,⟨⟨(R u14 Z459 14),(R Z5257 u63 63),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1336,Z6510,Z1336,Z1336⟩,⟨Z2161,Z7228,Z2161,Z2161⟩,Z3465⟩,⟨⟨(R u15 Z717 15),Z5473,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1501 32),(R Z6785 u16 16),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z7366,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4546 u62 62),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5765 u60 60) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,(R Z6989 u111 111),Z1816,Z1816⟩,⟨(R u117 Z2785 117),Z7683,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,(R Z5112 u60 60),Z281,Z281⟩,⟨Z1179,(R Z6224 u111 111),Z1179,Z1179⟩,⟨Z1977,Z7116,Z1977,Z1977⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z544 u79 79),(R Z5324 u60 60),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1373,Z6562,Z1373,Z1373⟩,⟨(R (R Z2241 u111 111) u123 123),Z7253,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3538⟩,⟨⟨(R u1 Z817 1),Z5534,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6835,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2582,(R Z7407 u16 16),Z2582,Z2582⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4616 u62 62),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z5816 u62 62) u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R Z7028 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2846 117),Z7744,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z5171 u63 63),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z6326 u16 16),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2027 u111 111),Z7148,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3319⟩,⟨⟨(R u68 Z589 68),(R Z5370 u60 60),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1422,Z6720,Z1422,Z1422⟩,⟨Z2318,(R Z7296 u16 16),Z2318,Z2318⟩,Z3594⟩,⟨⟨Z895,Z5572,Z895,Z895⟩,⟨(R (R Z1600 u79 79) u96 96),Z6874,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2639,(R Z7451 u16 16),Z2639,Z2639⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4726 u60 60) u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z5974,Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z7057,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2932 121),(R Z7800 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5214,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z6418,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z7182,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨(R Z651 u79 79),(R Z5411 u63 63),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1471,Z6755,Z1471,Z1471⟩,⟨(R u112 Z2376 112),Z7337,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3647⟩,⟨⟨Z940,Z5672,Z940,Z940⟩,⟨(R u65 Z1698 65),Z6908,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2714 u120 120),Z7501,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4418 u63 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z5729 u60 60),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,Z6947,Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7648,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z237 14),(R Z5085 u60 60),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1157,Z6146,Z1157,Z1157⟩,⟨Z1963,Z7086,Z1963,Z1963⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z490 u106 106),(R (R Z5274 u60 60) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,Z6537,Z1340,Z1340⟩,⟨Z2198,Z7232,Z2198,Z2198⟩,Z3493⟩,⟨⟨(R u15 Z721 15),(R Z5487 u63 63),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u14 Z1506 14),(R (R Z6790 u16 16) u111 111),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7374 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4566 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5778 u63 63) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z6998 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),Z7693,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z304,(R Z5137 u63 63),Z304,Z304⟩,⟨(R u56 Z1186 56),Z6260,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1995,Z7123,Z1995,Z1995⟩,Z3203⟩,⟨⟨(R u4 Z554 4),Z5329,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1384,Z6610,Z1384,Z1384⟩,⟨(R (R Z2267 u48 48) u60 60),Z7259,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3543⟩,⟨⟨(R u65 Z849 65),(R Z5541 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1555 32),Z6844,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2601,(R Z7428 u16 16),Z2601,Z2601⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4638 u60 60),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R (R Z5836 u60 60) u63 63),Z1088,Z1088⟩,⟨(R u68 Z1862 68),Z7041,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 Z2865 56),(R Z7756 u111 111),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u68 Z365 68),(R Z5182 u63 63),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z6342 u16 16),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u56 Z2033 56),(R Z7155 u111 111),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3339⟩,⟨⟨Z599,(R (R Z5379 u60 60) u106 106),Z599,Z599⟩,⟨Z1430,Z6727,Z1430,Z1430⟩,⟨Z2328,(R Z7301 u16 16),Z2328,Z2328⟩,Z3614⟩,⟨⟨Z903,(R Z5580 u63 63),Z903,Z903⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6886 u16 16),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2660 u123 123),(R Z7464 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3828⟩⟩,⟨⟨⟨Z175,(R (R Z4732 u62 62) u63 63),Z175,Z175⟩,⟨Z1118,Z5990,Z1118,Z1118⟩,⟨Z1919,Z7064,Z1919,Z1919⟩,⟨(R u121 Z2940 121),Z7813,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5224,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,Z6454,Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R Z7190 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3422⟩,⟨⟨(R u14 Z660 14),Z5423,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1475,Z6760,Z1475,Z1475⟩,⟨(R (R Z2399 u78 78) u106 106),Z7341,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3672⟩,⟨⟨Z952,(R Z5679 u63 63),Z952,Z952⟩,⟨Z1712,(R Z6917 u16 16),Z1712,Z1712⟩,⟨(R Z2718 u120 120),Z7525,(R Z2718 u120 120),(R Z2718 u120 120)⟩,(R Z4182 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4502 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5744 u60 60),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z6973,Z1789,Z1789⟩,⟨(R u117 Z2752 117),Z7661,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,(R Z5092 u106 106),Z251,Z251⟩,⟨Z1162,Z6172,Z1162,Z1162⟩,⟨Z1968,Z7095,Z1968,Z1968⟩,Z3098⟩,⟨⟨(R u15 Z512 15),Z5286,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1349,Z6545,Z1349,Z1349⟩,⟨Z2217,Z7236,Z2217,Z2217⟩,Z3500⟩,⟨⟨(R u15 Z725 15),(R (R Z5508 u62 62) u63 63),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z6820,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7385 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4585 u63 63) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5786 u60 60) u62 62) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),(R Z7006 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7707,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R Z329 u79 79),(R Z5147 u63 63),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R Z6294 u16 16),Z1211,Z1211⟩,⟨Z2002,Z7129,Z2002,Z2002⟩,(R Z3207 u128 128)⟩,⟨⟨(R u4 Z566 4),(R Z5338 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1392 u123 123),Z6646,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u112 Z2275 112),Z7268,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3572⟩,⟨⟨Z877,(R (R Z5549 u62 62) u106 106),Z877,Z877⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6852,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2607,(R Z7434 u16 16),Z2607,Z2607⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4686 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,(R (R Z5860 u60 60) u62 62),Z1100,Z1100⟩,⟨(R u53 Z1874 53),Z7045,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 (R u56 Z2879 56) 64),(R Z7763 u111 111),(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5192 u62 62) u63 63),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),Z6378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2052 u48 48),Z7161,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3353⟩,⟨⟨(R u15 Z615 15),(R Z5389 u63 63),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1442 u96 96),(R Z6733 u16 16),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2345 u111 111),(R Z7305 u16 16),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3632⟩,⟨⟨Z913,(R Z5653 u106 106),Z913,Z913⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6892,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2666,(R Z7475 u16 16),Z2666,Z2666⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5063 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,Z6040,Z1124,Z1124⟩,⟨Z1939,(R Z7071 u16 16),Z1939,Z1939⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7824 u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z5229,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z6466,Z1322,Z1322⟩,⟨(R Z2131 u106 106),(R Z7194 u16 16),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3451⟩,⟨⟨(R u14 Z670 14),(R Z5452 u62 62),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1485,Z6768,Z1485,Z1485⟩,⟨(R u15 Z2419 15),Z7351,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3682⟩,⟨⟨Z961,(R Z5697 u63 63),Z961,Z961⟩,⟨Z1729,Z6926,Z1729,Z1729⟩,⟨(R u53 Z2735 53),Z7576,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4246 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4306 u62 62),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R Z5708 u106 106),Z969,Z969⟩,⟨Z1744,(R Z6936 u16 16),Z1744,Z1744⟩,⟨(R u117 Z2740 117),(R Z7640 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z5071 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,Z6094,Z1129,Z1129⟩,⟨Z1951,(R Z7076 u16 16),Z1951,Z1951⟩,⟨(R u121 Z2974 121),(R Z7843 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z446 14),Z5249,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1330,Z6493,Z1330,Z1330⟩,⟨Z2154,(R (R Z7199 u16 16) u111 111),Z2154,Z2154⟩,Z3458⟩,⟨⟨(R u14 Z677 14),(R Z5465 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1498,(R Z6782 u16 16),Z1498,Z1498⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z7358,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4520,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5758 u60 60) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,Z6980,Z1813,Z1813⟩,⟨(R u53 Z2760 53),(R Z7675 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z277,Z5107,Z277,Z277⟩,⟨Z1176,Z6198,Z1176,Z1176⟩,⟨Z1974,Z7112,Z1974,Z1974⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R Z540 u79 79),(R (R Z5311 u60 60) u63 63),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1369,(R Z6557 u111 111),Z1369,Z1369⟩,⟨(R (R Z2238 u111 111) u123 123),Z7250,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3530⟩,⟨⟨(R u15 Z731 15),(R Z5530 u62 62),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1544,Z6827,Z1544,Z1544⟩,⟨Z2576,Z7393,Z2576,Z2576⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4609 u60 60),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z5804 u60 60),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z7022,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2843 117),Z7736,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5164 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6309 u16 16),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2024 u111 111),Z7135,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z5361 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1405 32),Z6714,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2295,(R Z7287 u111 111),Z2295,Z2295⟩,Z3589⟩,⟨⟨Z888,(R Z5563 u60 60),Z888,Z888⟩,⟨Z1592,Z6870,Z1592,Z1592⟩,⟨Z2623,(R Z7447 u16 16),Z2623,Z2623⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4705 u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R (R Z5868 u62 62) u63 63),Z1108,Z1108⟩,⟨(R u117 Z1905 117),(R Z7050 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2927 57),(R Z7784 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z384,(R Z5206 u62 62),Z384,Z384⟩,⟨Z1288,Z6409,Z1288,Z1288⟩,⟨(R u112 Z2071 112),Z7176,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3375⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5405 u60 60),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1447,Z6752,Z1447,Z1447⟩,⟨(R u14 Z2355 14),Z7333,(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3641⟩,⟨⟨Z922,(R (R Z5669 u60 60) u106 106),Z922,Z922⟩,⟨(R u65 Z1689 65),(R Z6902 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2701,(R (R Z7483 u16 16) u111 111),Z2701,Z2701⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4362 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z5716 u63 63) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R Z6942 u16 16),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2744 117),Z7645,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z5077,Z225,Z225⟩,⟨Z1151,Z6129,Z1151,Z1151⟩,⟨Z1959,(R Z7080 u16 16),Z1959,Z1959⟩,(R u121 Z2981 121)⟩,⟨⟨Z464,(R Z5265 u60 60),Z464,Z464⟩,⟨Z1337,Z6526,Z1337,Z1337⟩,⟨Z2189,Z7229,Z2189,Z2189⟩,Z3467⟩,⟨⟨(R u15 Z718 15),(R Z5479 u62 62),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1502 32),(R Z6786 u16 16),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R Z7367 u111 111),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4548 u62 62),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5766 u62 62) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,Z6992,Z1817,Z1817⟩,⟨(R u117 Z2786 117),(R Z7685 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z5114 u63 63),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1180,(R Z6233 u16 16),Z1180,Z1180⟩,⟨Z1982,Z7118,Z1982,Z1982⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z545 u79 79),(R Z5325 u62 62),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1375,(R Z6592 u111 111),Z1375,Z1375⟩,⟨Z2242,(R Z7254 u111 111),Z2242,Z2242⟩,Z3539⟩,⟨⟨(R u65 Z840 65),Z5537,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6836 u111 111),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2585,(R Z7423 u16 16),Z2585,Z2585⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4620 u63 63),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z5825 u60 60),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R Z7031 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2847 117),(R Z7745 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),Z5178,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z6330 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2028 u111 111),Z7150,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3325⟩,⟨⟨(R u68 Z590 68),(R Z5371 u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1423,Z6721,Z1423,Z1423⟩,⟨Z2319,(R Z7297 u16 16),Z2319,Z2319⟩,Z3595⟩,⟨⟨Z897,(R Z5574 u60 60),Z897,Z897⟩,⟨(R Z1601 u96 96),(R Z6878 u111 111),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2645,(R Z7457 u16 16),Z2645,Z2645⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4729 u62 62) u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,Z5982,Z1115,Z1115⟩,⟨(R u117 Z1913 117),Z7058,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2933 121),(R Z7805 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5220 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z6426,Z1305,Z1305⟩,⟨(R u57 Z2089 57),Z7184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3417⟩,⟨⟨(R u14 Z657 14),(R (R Z5415 u60 60) u62 62),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1472,Z6756,Z1472,Z1472⟩,⟨(R u112 Z2377 112),Z7338,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3649⟩,⟨⟨Z941,Z5675,Z941,Z941⟩,⟨(R u65 Z1700 65),Z6911,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),Z7502,(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R Z4151 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4474 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z5730 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z6953,Z1782,Z1782⟩,⟨(R u117 Z2749 117),(R Z7649 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z5086 u62 62),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1158,Z6150,Z1158,Z1158⟩,⟨Z1965,Z7089,Z1965,Z1965⟩,Z3092⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5275 u62 62) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1341,Z6538,Z1341,Z1341⟩,⟨Z2207,Z7233,Z2207,Z2207⟩,Z3495⟩,⟨⟨(R u15 Z722 15),(R Z5498 u63 63),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u14 Z1508 14),(R Z6791 u16 16),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7379,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4569 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5780 u60 60) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),Z7002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2805 u120 120),(R Z7694 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z317,(R Z5138 u106 106),Z317,Z317⟩,⟨(R u56 (R u32 Z1191 32) 56),Z6280,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1998,Z7124,Z1998,Z1998⟩,Z3204⟩,⟨⟨(R u4 Z555 4),Z5332,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1389 u123 123),(R Z6618 u111 111),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2268 u48 48) u60 60),Z7261,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3563⟩,⟨⟨Z859,(R Z5543 u106 106),Z859,Z859⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z6845 u111 111),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2602,(R Z7430 u16 16),Z2602,Z2602⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4646 u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,(R (R Z5837 u62 62) u63 63),Z1093,Z1093⟩,⟨(R u68 Z1863 68),Z7042,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 (R u56 Z2876 56) 64),Z7757,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5186 u63 63),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z6354,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u56 Z2036 56),Z7158,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3341⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z5381 u63 63) u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1435,(R Z6728 u111 111),Z1435,Z1435⟩,⟨Z2330,(R Z7302 u16 16),Z2330,Z2330⟩,Z3616⟩,⟨⟨Z905,(R (R Z5584 u60 60) u62 62),Z905,Z905⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6889,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R Z2661 u123 123),(R (R Z7465 u16 16) u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5057,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,Z5998,Z1119,Z1119⟩,⟨Z1924,(R Z7065 u111 111),Z1924,Z1924⟩,⟨(R u121 Z2942 121),Z7819,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5225 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,Z6456,Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R Z7191 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3424⟩,⟨⟨(R u14 Z661 14),(R Z5430 u63 63),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1476,(R Z6761 u111 111),Z1476,Z1476⟩,⟨Z2412,Z7347,Z2412,Z2412⟩,Z3674⟩,⟨⟨Z954,(R Z5684 u60 60),Z954,Z954⟩,⟨Z1718,Z6920,Z1718,Z1718⟩,⟨(R u53 Z2725 53),(R Z7528 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4186 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4506 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z5745 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,Z6976,Z1790,Z1790⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7663,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z264,Z5094,Z264,Z264⟩,⟨Z1163,(R Z6174 u16 16),Z1163,Z1163⟩,⟨Z1970,Z7101,Z1970,Z1970⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z517,(R Z5289 u60 60),Z517,Z517⟩,⟨Z1363,Z6546,Z1363,Z1363⟩,⟨Z2219,Z7238,Z2219,Z2219⟩,Z3505⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z5523,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R u14 Z1517 14),Z6821,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7386,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4586 u63 63) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5787 u60 60) u63 63) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z7009,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7708,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z330,(R Z5149 u106 106),Z330,Z330⟩,⟨(R Z1229 u96 96),(R Z6298 u16 16),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2003,Z7131,Z2003,Z2003⟩,(R Z3208 u128 128)⟩,⟨⟨(R u68 Z574 68),(R Z5339 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1393 u123 123),Z6654,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2278,Z7274,Z2278,Z2278⟩,Z3574⟩,⟨⟨Z879,(R (R Z5550 u63 63) u106 106),Z879,Z879⟩,⟨Z1564,(R Z6853 u111 111),Z1564,Z1564⟩,⟨Z2608,(R Z7435 u16 16),Z2608,Z2608⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4690 u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z5861 u60 60) u63 63),Z1101,Z1101⟩,⟨(R u53 Z1879 53),Z7046,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u56 Z2882 56),Z7772,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u68 Z373 68),Z5194,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),Z6382,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2058 112),Z7163,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3355⟩,⟨⟨Z644,Z5392,Z644,Z644⟩,⟨(R Z1443 u96 96),Z6737,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2346,Z7316,Z2346,Z2346⟩,Z3633⟩,⟨⟨Z914,Z5654,Z914,Z914⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6895,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u56 Z2667 56),(R (R Z7476 u16 16) u111 111),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5064,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,Z6061,Z1125,Z1125⟩,⟨Z1942,(R Z7072 u16 16),Z1942,Z1942⟩,⟨(R u57 Z2954 57),(R Z7834 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5232 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,Z6470,Z1325,Z1325⟩,⟨Z2145,(R Z7195 u16 16),Z2145,Z2145⟩,Z3452⟩,⟨⟨(R u14 Z671 14),(R Z5453 u63 63),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1487,Z6769,Z1487,Z1487⟩,⟨(R u112 Z2491 112),Z7353,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3683⟩,⟨⟨Z964,(R Z5701 u63 63),Z964,Z964⟩,⟨Z1734,Z6928,Z1734,Z1734⟩,⟨(R u53 Z2736 53),Z7591,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4250 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26886 ok26886)
