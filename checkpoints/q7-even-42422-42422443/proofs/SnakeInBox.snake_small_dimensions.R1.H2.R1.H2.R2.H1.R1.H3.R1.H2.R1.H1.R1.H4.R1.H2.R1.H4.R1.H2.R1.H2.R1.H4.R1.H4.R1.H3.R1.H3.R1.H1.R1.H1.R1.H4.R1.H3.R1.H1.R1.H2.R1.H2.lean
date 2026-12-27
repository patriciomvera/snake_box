import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s30849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 117659421818926) (lf 3288670247) (lf 3288670247)) (node (lf 4094107697) (lf 1022418280549646358) (lf 4094107697) (lf 4094107697)) (node (lf 1080992019110232232) (lf 8560226103384309628990) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1646725) (lf 3187075) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 15435874400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 140749837197368) (lf 1679563) (lf 1679563)) (lf 141303419363505)) (node (node (lf 11879456909) (lf 16912523388) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 918829987938271278) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 7969741115451901263886) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1040507)) (node (node (lf 1302559) (lf 138547391594550) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 1135033558256894048) (lf 105015911276715) (lf 105015911276715)) (node (lf 1567320846489067596) (lf 1153018272636338212) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3293461))) (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 131953475846196) (lf 12416589993) (lf 12416589993)) (node (lf 11953940561512800755716) (lf 1022425977399590938) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941675) (lf 1153042464845299792) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 9060515845) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 139654083887216) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827885064449117683724) (lf 1022435875822960708) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 958547)) (node (node (lf 801725406134829203) (lf 963864887183458348) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103916265447573) (lf 927840485727911988) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449541) (lf 1153030365788028942) (lf 16443449541) (lf 16443449541)) (lf 1153060608667254972)) (node (node (lf 10671546511) (lf 1144027564110495822) (lf 10671546511) (lf 10671546511)) (node (lf 8389107757) (lf 1022401787203895308) (lf 8389107757) (lf 8389107757)) (node (lf 6510321753) (lf 7674674293757002055728) (lf 6510321753) (lf 6510321753)) (lf 3326241))) (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 117660227125306) (lf 12550758563) (lf 12550758563)) (node (lf 127008023109831) (lf 140752723410980) (lf 127008023109831) (lf 127008023109831)) (lf 7315497005)) (node (node (lf 918813498284261508) (lf 442375) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 927828391368441886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 140752723837016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389599349)) (node (node (lf 7895918115861830975622) (lf 1035923580733145134) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 139646433427510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713788998) (lf 8560226080294565445652) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 141304359002353)) (node (node (lf 12013838499) (lf 1144040758250029158) (lf 12013838499) (lf 12013838499)) (node (lf 4228309039) (lf 1022401787338113038) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 8117540266714912718896) (lf 57731273252903) (lf 57731273252903)) (lf 3440943))) (node (node (node (lf 335879) (lf 3375473) (lf 335879) (lf 335879)) (node (lf 97318390292621) (lf 117661569302606) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 1022425978875985968) (lf 7047159881) (lf 7047159881)) (lf 7449731119)) (node (node (lf 7600842271574581174406) (lf 1089632) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 132503030849709) (lf 7527082324569524437036) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405666967695) (lf 1153029266142167052) (lf 131405666967695) (lf 131405666967695)) (lf 8523800631)) (node (node (lf 12416393367) (lf 1035926879268028468) (lf 12416393367) (lf 12416393367)) (node (lf 12416614552) (lf 1080976068271964236) (lf 12416614552) (lf 12416614552)) (node (lf 53332287348761) (lf 1153025968278323222) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 810742502000967812) (lf 139648580960286) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 105015911243935) (lf 1022407285298987028) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500755045) (lf 8117423179721670639676) (lf 66527500755045) (lf 66527500755045)) (lf 3359035)))) (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 131953073193006) (lf 3825541157) (lf 3825541157)) (node (lf 1441185969646010416) (lf 1022425977131155478) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909421) (lf 1153042463637340222) (lf 909421) (lf 909421))) (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 34637904994347) (lf 17046683744) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893197963) (lf 1022421581634715708) (lf 13893197963) (lf 13893197963)) (lf 141303419314385)) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1080959575597514798) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 7969786151448175050766) (lf 132505178579145) (lf 132505178579145)) (lf 14020088513050675347516)) (node (node (lf 2080563215) (lf 102263507681338) (lf 2080563215) (lf 2080563215)) (node (lf 855787295844221082) (lf 126451891093604) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980353229) (lf 7969849213937586257956) (lf 16980353229) (lf 16980353229)) (lf 3227927))) (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 12482723894) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1044959918455324698) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 1153049062720471132) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 10603446279) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 774706003769131038) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 1022431477910601798) (lf 112713566560397) (lf 112713566560397)) (lf 811091)) (node (node (lf 1243022086067363844) (lf 1035922481221517356) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 6936804533563976614036) (lf 1135006070466150452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482261) (lf 8117540248023215046670) (lf 16443482261) (lf 16443482261)) (lf 14093884496544902529086)) (node (node (lf 253977) (lf 9060515936) (lf 253977) (lf 253977)) (node (lf 139100906021037) (lf 1022418279878557708) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 7969840213335401267248) (lf 827491) (lf 827491)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (node (lf 33538124898317) (lf 131953878499386) (lf 33538124898317) (lf 33538124898317)) (node (lf 8486466157489772093574) (lf 1022421580158320678) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16980484301)) (node (node (lf 1171471) (lf 12482723847) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 86868130267166) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 7674485122781442850828) (lf 1695823) (lf 1695823)) (lf 8389566517)) (node (node (lf 1253401) (lf 1144009971790233646) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 1135009369001033786) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 7010456384819777716246) (lf 16577667287) (lf 16577667287)) (lf 141304291885296)) (node (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1022418280012775438) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 7674692312553558081592) (lf 131407277777063) (lf 131407277777063)) (lf 3309873))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 131955220676686) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 1044959919931719728) (lf 15638012103) (lf 15638012103)) (lf 16175194287)) (node (node (lf 139279) (lf 819207) (lf 139279) (lf 139279)) (node (lf 1080961229026328744) (lf 8855247897879028072492) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 131405532684431) (lf 1153049057351761932) (lf 131405532684431) (lf 131405532684431)) (lf 17114783975)) (node (node (lf 14564139161) (lf 98964972961844) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 113256409333838) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1153035863883120662) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244301)) (node (node (lf 56628540203047) (lf 112161729380396) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015844126878) (lf 1022420479438716948) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755017) (lf 1153030368875036732) (lf 66527500755017) (lf 66527500755017)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 12080037940) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 1044959918186889238) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 8560226107782356140102) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 16912449636) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921869) (lf 1044959920737026108) (lf 44535388921869) (lf 44535388921869)) (lf 9445818464107210014928)) (node (node (lf 1812127763) (lf 1144001175697211422) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 1144009971320422446) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 7010591488410552565774) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141304224653533)) (node (node (lf 34636696870935) (lf 112159112331340) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 138546787582052) (lf 1548349) (lf 1548349)) (node (lf 2089167) (lf 8117360117232259432486) (lf 2089167) (lf 2089167)) (lf 3162395))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 786486) (lf 3959775267) (lf 3959775267)) (node (lf 47834057990211) (lf 1022418281489170468) (lf 47834057990211) (lf 47834057990211)) (lf 7584194661)) (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 837756396002263070) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 140752723689542) (lf 130306960662733) (lf 130306960662733)) (lf 2023669)) (node (node (lf 1237015) (lf 1144008872278605868) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9372080995515052818484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134155184308372) (lf 7969669061156398088212) (lf 134155184308372) (lf 134155184308372)) (lf 17249067255)) (node (node (lf 794655) (lf 8053882885) (lf 794655) (lf 794655)) (node (lf 138551150198956) (lf 1022425976460066828) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859779) (lf 8117423173124600873008) (lf 1859779) (lf 1859779)) (lf 3227943))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 113263388508236) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 1022435873809694758) (lf 5436416071) (lf 5436416071)) (lf 8523751535)) (node (node (lf 81605370651179753903570950) (lf 13691314252) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703087) (lf 1035914782559731742) (lf 7583703087) (lf 7583703087)) (node (lf 12322920481182758551566) (lf 6789140486433576091660) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2007221)) (node (node (lf 5972893719) (lf 918833288956182580) (lf 5972893719) (lf 5972893719)) (node (lf 8120639543) (lf 1144016568390189114) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 6936804516513626652694) (lf 16577650887) (lf 16577650887)) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 113260301500446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 1022425976594284558) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 1153025970560024632) (lf 131407143297191) (lf 131407143297191)) (lf 3473717))) (node (node (node (lf 79791760605869320014184452) (lf 3539315) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 14362083414) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 1022420481854636088) (lf 14564335817) (lf 14564335817)) (lf 17114718383)) (node (node (lf 3288473613) (lf 16107217008) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1135001672419639340) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 7010438366023221690382) (lf 53331750412365) (lf 53331750412365)) (lf 66528306077785)) (node (node (lf 102815008776339) (lf 102263507337270) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550600218) (lf 1144027563506466894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 1153018271965249562) (lf 1810635) (lf 1810635)) (lf 3211535)) (node (node (lf 127005338427555) (lf 11543543852) (lf 127005338427555) (lf 127005338427555)) (node (lf 139650795946142) (lf 1022431474555158548) (lf 139650795946142) (lf 139650795946142)) (node (lf 66527500738633) (lf 8117540273311982485564) (lf 66527500738633) (lf 66527500738633)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 117659824472116) (lf 15637749927) (lf 15637749927)) (node (lf 42336097181763) (lf 1022413882771505178) (lf 42336097181763) (lf 42336097181763)) (node (lf 109412288176133264657432618) (lf 1153049061244076102) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 138553901154406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 1022431477373730878) (lf 44535388872717) (lf 44535388872717)) (lf 9445818464106941382832)) (node (node (lf 12013707411) (lf 94566925910060) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 837768494790950964) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151171) (lf 8117423154432903200782) (lf 5839151171) (lf 5839151171)) (lf 139104127525053)) (node (node (lf 105014032031887) (lf 113258623959118) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 124807724097604) (lf 68723570860085) (lf 68723570860085)) (node (lf 14430101663) (lf 8117423167627042734118) (lf 14430101663) (lf 14430101663)) (lf 3178785))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 16912449590) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 1022431475628900388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389501029)) (node (node (lf 9887797121270329483268) (lf 12080685108) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7010555477762724118670) (lf 7600977379558972555294) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 140751447810128) (lf 130305886822541) (lf 130305886822541)) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 837765197128482862) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 139646433230902) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 7674638249566820237332) (lf 48934106587159) (lf 48934106587159)) (lf 17249067199)) (node (node (lf 1335331) (lf 139646903238756) (lf 1335331) (lf 1335331)) (node (lf 4228341815) (lf 1044959917515800588) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 7969930285327948841008) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391789))) (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 131955086458956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286981) (lf 1022418282294476848) (lf 5973286981) (lf 5973286981)) (lf 7449927759)) (node (node (lf 113811198828687) (lf 14362001413) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703081) (lf 1035914783767707678) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 6936804511016068513804) (lf 14027448519) (lf 14027448519)) (lf 8121147479)) (node (node (lf 466969) (lf 98962489376773) (lf 466969) (lf 466969)) (node (lf 8120639529) (lf 9371873843126332932172) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270018969750) (lf 1153022669743390742) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178761)) (node (node (lf 99517413531813) (lf 126454441230366) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638307647519) (lf 1044959917650018318) (lf 34638307647519) (lf 34638307647519)) (node (lf 8781695141208057757862) (lf 1153040264211398712) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473719))) (node (node (node (lf 1646727) (lf 3424633) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 14362280022) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 1022431476971077688) (lf 5302231115) (lf 5302231115)) (lf 13577312605488510992464)) (node (node (lf 5436219409) (lf 1089656) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 95663954509870) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 7010456380421731205134) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466033208)) (node (node (lf 12550660251) (lf 8926298166) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559963) (lf 126450683117664) (lf 105016045559963) (lf 105016045559963)) (node (lf 14765605018) (lf 1153035864151556122) (lf 14765605018) (lf 14765605018)) (lf 3178773)) (node (node (lf 1035923583082487942) (lf 138550008840236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 516157) (lf 140752723279892) (lf 516157) (lf 516157)) (node (lf 132506789404873) (lf 1153049060572987452) (lf 132506789404873) (lf 132506789404873)) (lf 3424579))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 11677728814) (lf 3825541159) (lf 3825541159)) (node (lf 499769) (lf 1022420479572934678) (lf 499769) (lf 499769)) (node (lf 128108541313192) (lf 1153035866567475262) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1253521) (lf 3219847) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 16107044960) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 140752723574840) (lf 13758980235) (lf 13758980235)) (lf 132507191877809)) (node (node (lf 14026940557) (lf 16912449543) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 927837187193028654) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 8117315068041846112270) (lf 132505178595533) (lf 132505178595533)) (lf 1007675)) (node (node (lf 2080595991) (lf 139647037456438) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 1144040757645852768) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810637) (lf 7674674287159932289060) (lf 1810637) (lf 1810637)) (lf 3326229))) (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 12080578612) (lf 15637815465) (lf 15637815465)) (node (lf 13758931139) (lf 1022431474957811738) (lf 13758931139) (lf 13758931139)) (node (lf 1958115) (lf 1153049061915164752) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 126452897726469) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 16912449656) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 1022438074846249028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958515)) (node (node (lf 1220629) (lf 94564442800133) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8486430114392524308532) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 7969930266636251168782) (lf 14564237461) (lf 14564237461)) (lf 1139544861982818492)) (node (node (lf 12819095703) (lf 1144031962157006934) (lf 12819095703) (lf 12819095703)) (node (lf 68723570810925) (lf 1022407284762116108) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321745) (lf 8117396151526836600880) (lf 6510321745) (lf 6510321745)) (lf 3178789))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 12483035194) (lf 12550758539) (lf 12550758539)) (node (lf 7896134315035445444742) (lf 1022413883576811558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980517101)) (node (node (lf 7527046280383705464964) (lf 1105974) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 927828392710619166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 1044959922884509788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121131109)) (node (node (lf 963853893275631750) (lf 1035923580867362862) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 9371873833230728282170) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788950) (lf 1153035863748902932) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304291885296)) (node (node (lf 11476983971) (lf 138547391594616) (lf 11476983971) (lf 11476983971)) (node (lf 4228309023) (lf 1022407284896333838) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563847118798918) (lf 1153040263674527792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327))) (node (node (node (lf 598023) (lf 3408241) (lf 598023) (lf 598023)) (node (lf 95119232770189) (lf 13825212494) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 1022431476434206768) (lf 13490512069) (lf 13490512069)) (lf 16175194343)) (node (node (lf 7600842271574514024582) (lf 786439) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132503030833321) (lf 7600869300864496861228) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893198023) (lf 1153030365653811212) (lf 13893198023) (lf 13893198023)) (lf 7986798679)) (node (node (lf 14563877015) (lf 1035926879402246196) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 112158239916108) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769417) (lf 8560181045397803286550) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 810742502202318980) (lf 98967589650476) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200551866543) (lf 1022408384810631188) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498665) (lf 1153025970828460092) (lf 57731273498665) (lf 57731273498665)) (lf 3391803)))) (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 11677925422) (lf 7046766629) (lf 7046766629)) (node (lf 1597507) (lf 1022431474689376278) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 1153035866970128452) (lf 893027) (lf 893027))) (node (node (lf 1646745) (lf 3441021) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 15435874404) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663171) (lf 1022424880169648188) (lf 1663171) (lf 1663171)) (lf 141303419314353)) (node (node (lf 1543675923) (lf 17046683655) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1144009971320225838) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579089) (lf 8117360104038119899150) (lf 132505178579089) (lf 132505178579089)) (lf 14020088513050675216444)) (node (node (lf 4228112407) (lf 1080966174076698682) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844155546) (lf 1135033558256894052) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1761487) (lf 8560226089090658467876) (lf 1761487) (lf 1761487)) (lf 3277079))) (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 13690830902) (lf 3959791659) (lf 3959791659)) (node (lf 47834058006599) (lf 140752723329050) (lf 47834058006599) (lf 47834058006599)) (lf 1859755)) (node (node (lf 11476885643) (lf 10604306462) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 9371720695450234617886) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793849485) (lf 1022435875957178438) (lf 121509793849485) (lf 121509793849485)) (lf 811059)) (node (node (lf 12147925139) (lf 1080958476085460997) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 1144013269855141940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443285653) (lf 1153040261392826382) (lf 16443285653) (lf 16443285653)) (lf 1720444884832141374)) (node (node (lf 6509813785) (lf 126452763508836) (lf 6509813785) (lf 6509813785)) (node (lf 139100905971885) (lf 1022420478901846028) (lf 139100905971885) (lf 139100905971885)) (node (lf 843875) (lf 8117414165925346115632) (lf 843875) (lf 843875)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 12483231802) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 1022424878693253158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484269)) (node (node (lf 25840603766799) (lf 12483354682) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688749) (lf 1080950779504492574) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523139599) (lf 1152999579327774732) (lf 44535523139599) (lf 44535523139599)) (lf 7852564533)) (node (node (lf 1677910037) (lf 1144009971924451374) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 1144016568389992506) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384919) (lf 1153006177068728342) (lf 14564384919) (lf 14564384919)) (lf 17249059056)) (node (node (lf 55528357437477) (lf 10603642910) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 1022420479036063758) (lf 8523341855) (lf 8523341855)) (node (lf 135805324288199) (lf 1153024871048380472) (lf 135805324288199) (lf 135805324288199)) (lf 3375413))) (node (node (node (lf 335897) (lf 3506545) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 13825409102) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 140749300326448) (lf 14027399365) (lf 14027399365)) (lf 17114718439)) (node (node (lf 3288473615) (lf 1106020) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328720) (lf 9371756731943835041836) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040714383) (lf 1153002877996924942) (lf 16040714383) (lf 16040714383)) (lf 17114783959)) (node (node (lf 1269787) (lf 98964099989511) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 1135020364117311566) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 8560262110191096102934) (lf 14564384969) (lf 14564384969)) (lf 3260685)) (node (node (lf 88858040197222780681601030) (lf 113261241024556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139650796044462) (lf 1022421578950361108) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500754985) (lf 7969930291925018607676) (lf 66527500754985) (lf 66527500754985)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3440975) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 102266661453876) (lf 11342766245) (lf 11342766245)) (node (lf 13624729795) (lf 140752723296278) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 1153035867104346182) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743823) (lf 17046683748) (lf 34637770743823) (lf 34637770743823)) (node (lf 42336231399437) (lf 140752723607612) (lf 42336231399437) (lf 42336231399437)) (lf 9445818464107210014896)) (node (node (lf 5570224147) (lf 783720902088310828) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 1035926877187260468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823360118928) (lf 1153022669206519822) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 141304224653501)) (node (node (lf 87421577519247) (lf 1080976069681348684) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124085) (lf 139646433427556) (lf 4094124085) (lf 4094124085)) (node (lf 1695903) (lf 1153018272770555942) (lf 1695903) (lf 1695903)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 819254) (lf 3959775243) (lf 3959775243)) (node (lf 56630687948871) (lf 1022420480512458788) (lf 56630687948871) (lf 56630687948871)) (lf 8389533805)) (node (node (lf 42334217707533) (lf 11678031918) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 1144001175226859550) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301325) (lf 1022435876628267088) (lf 121510062301325) (lf 121510062301325)) (lf 2007267)) (node (node (lf 30238650327059) (lf 1144008872412823596) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 1144016568389681206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154915709076) (lf 1153003977911222292) (lf 134154915709076) (lf 134154915709076)) (lf 141304358953151)) (node (node (lf 794649) (lf 8926462052) (lf 794649) (lf 794649)) (node (lf 1135011022429913260) (lf 1022431474018287628) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859747) (lf 1153025970023153712) (lf 1859747) (lf 1859747)) (lf 3260711))) (node (node (node (lf 319495) (lf 3211625) (lf 319495) (lf 319495)) (node (lf 90671650296583557193433100) (lf 13690994764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286983) (lf 1022438072832983078) (lf 5973286983) (lf 5973286983)) (lf 7584211023)) (node (node (lf 81605370723237347941498886) (lf 13825064965) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288703017) (lf 1080950779504525342) (lf 3288703017) (lf 3288703017)) (node (lf 12322920480632667160590) (lf 1153011673955860492) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2023543)) (node (node (lf 204821) (lf 927840488210939956) (lf 204821) (lf 204821)) (node (lf 66524279136281) (lf 9372080998813587701818) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430036119) (lf 7010591492808599076886) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 117658348077086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576082975) (lf 1022431474152505358) (lf 34638576082975) (lf 34638576082975)) (node (lf 135805189808295) (lf 1153029269094957112) (lf 135805189808295) (lf 135805189808295)) (lf 3522869))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 14362116182) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 1022421581366280248) (lf 15638077641) (lf 15638077641)) (lf 16040714415)) (node (node (lf 5435957261) (lf 16107044871) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1144008871808794668) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 7305586271203111387150) (lf 62127843434573) (lf 62127843434573)) (lf 66527500640313)) (node (node (lf 10671579283) (lf 112159112134710) (lf 10671579283) (lf 10671579283)) (node (lf 94905178115550791936065562) (lf 1135024762163822678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810587) (lf 6936804518712649908250) (lf 1810587) (lf 1810587)) (lf 3244303)) (node (node (lf 783718705347707014) (lf 126455380754476) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1144019321196232862) (lf 1022435872601735188) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738601) (lf 1153040264479834172) (lf 66527500738601) (lf 66527500738601)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 12080382004) (lf 11879653541) (lf 11879653541)) (node (lf 11953832472922519257092) (lf 1022418280818081818) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 8560262142076933308496) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 139653412798566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 1044959920871243838) (lf 51132727140365) (lf 51132727140365)) (lf 9445818463007429755056)) (node (node (lf 10403111059) (lf 837764097616855084) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 9371783757939645825076) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836805) (lf 1153025967741452302) (lf 14832836805) (lf 14832836805)) (lf 1153060609204256988)) (node (node (lf 10671579279) (lf 1080977169192976462) (lf 10671579279) (lf 10671579279)) (node (lf 68723570860077) (lf 1022395190134030348) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521759) (lf 1153025969352065062) (lf 17114521759) (lf 17114521759)) (lf 3211553))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 17046683702) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 1022435873675477028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315693613)) (node (node (lf 95117487743115) (lf 12080021511) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 918821191845249054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629901) (lf 140752723771472) (lf 130306960629901) (lf 130306960629901)) (lf 1859763)) (node (node (lf 84023517546404981246148614) (lf 918829990421299246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 126450683117622) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254343) (lf 1153018271562596372) (lf 65426915254343) (lf 65426915254343)) (lf 17114783935)) (node (node (lf 2617548835) (lf 126451891093509) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 140752723214348) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 8117504237917893689392) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 13691191372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028805) (lf 1022420481317765168) (lf 7047028805) (lf 7047028805)) (lf 7449927727)) (node (node (lf 6420178585566483398790) (lf 14362001415) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91882494582086001678942224) (lf 6641611587432091074604) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 8117414146134136815628) (lf 114912858267791) (lf 114912858267791)) (lf 8121147447)) (node (node (lf 729113) (lf 98962489376775) (lf 729113) (lf 729113)) (node (lf 94300641405253634983526424) (lf 112156897706060) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 7010609507207108591638) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 6641602578041397330052) (lf 131951999451166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216672815) (lf 140752723230734) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 7305766440476973973564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522871))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214723) (lf 1022435875017654328) (lf 5302214723) (lf 5302214723)) (lf 13577312605488510992432)) (node (node (lf 9731956877) (lf 983047) (lf 9731956877) (lf 9731956877)) (node (lf 3959840787) (lf 1144009971319881774) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 1153006176531857422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13872496543862660726840)) (node (node (lf 12550627475) (lf 126452763508790) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 131948912345184) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 1153042461221421082) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228325425) (lf 1022401787874983958) (lf 4228325425) (lf 4228325425)) (node (lf 132506789404841) (lf 1153030369009254462) (lf 132506789404841) (lf 132506789404841)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 7046766631) (lf 11677761582) (lf 7046766631) (lf 7046766631)) (node (lf 499761) (lf 1022421579084578838) (lf 499761) (lf 499761)) (node (lf 1080992019110232232) (lf 8117540274411494113342) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1384593) (lf 3375485) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 983136) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 140749837393976) (lf 13893198019) (lf 13893198019)) (lf 141303419347153)) (node (node (lf 14027202705) (lf 16912539772) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 963865985822670894) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 1153012773601722382) (lf 132505178595529) (lf 132505178595529)) (lf 2072701)) (node (node (lf 2080595983) (lf 918836587491065914) (lf 2080595983) (lf 2080595983)) (node (lf 105015911211163) (lf 139646433427552) (lf 105015911211163) (lf 105015911211163)) (node (lf 2072797) (lf 1153022670682914852) (lf 2072797) (lf 2072797)) (lf 3162391))) (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 138550545711156) (lf 15637881001) (lf 15637881001)) (node (lf 13758963909) (lf 1022435873004388378) (lf 13758963909) (lf 13758963909)) (node (lf 1958091) (lf 8560280160873489334360) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 8926461959) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 17046683768) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301387) (lf 1044959921273897028) (lf 121510062301387) (lf 121510062301387)) (lf 974947)) (node (node (lf 1243006692703223812) (lf 94564442800135) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702591025317) (lf 1080962874132398132) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449493) (lf 8117504219226196017166) (lf 16443449493) (lf 16443449493)) (lf 2089087)) (node (node (lf 12819095695) (lf 6711672837) (lf 12819095695) (lf 12819095695)) (node (lf 103916399665325) (lf 1022408384273760268) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288977) (lf 1153022671488221232) (lf 6510288977) (lf 6510288977)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3375461) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 12483067962) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 1022418281623388198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175177933)) (node (node (lf 918828891447050372) (lf 12482723845) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 963857188119035934) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 140752723869788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121131061)) (node (node (lf 963857191877664902) (lf 1080959577006932014) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730988573316399126) (lf 963872581281824826) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419007622332438) (lf 1153049057888632852) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304291885296)) (node (node (lf 12013854883) (lf 94568603549726) (lf 12013854883) (lf 12013854883)) (node (lf 8523341879) (lf 1022408384407977998) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 1153042462697816112) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178801))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 13825245262) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 1022435874480783408) (lf 14027399367) (lf 14027399367)) (lf 17114734831)) (node (node (lf 1187857) (lf 1106016) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 810742497369554988) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893197967) (lf 1153035863212032012) (lf 13893197967) (lf 13893197967)) (lf 7986798647)) (node (node (lf 12416393365) (lf 1080962874132037637) (lf 12416393365) (lf 12416393365)) (node (lf 12416516248) (lf 8855473095452583051340) (lf 12416516248) (lf 12416516248)) (node (lf 12691792317210438467608) (lf 1153030366324899862) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178765)) (node (node (lf 1368103) (lf 11543167020) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 1022413882368851988) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642343) (lf 1153029269363392572) (lf 66528037642343) (lf 66528037642343)) (lf 3440955)))) (node (node (node (node (lf 548871) (lf 3260743) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 138550143057966) (lf 3825606697) (lf 3825606697)) (node (lf 4765294659) (lf 1022435872735952918) (lf 4765294659) (lf 4765294659)) (node (lf 1007725) (lf 1153042464039993412) (lf 1007725) (lf 1007725))) (node (node (lf 1646761) (lf 3473789) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 16107044964) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 1022431477239513148) (lf 1663115) (lf 1663115)) (lf 132506789224625)) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 1080959575597547566) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823360118984) (lf 1153018271159943182) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 14020088513050138345532)) (node (node (lf 4228112399) (lf 927853682350473292) (lf 4228112399) (lf 4228112399)) (node (lf 846779546229620890) (lf 1144040757645852772) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2089175) (lf 1153035864822644772) (lf 2089175) (lf 2089175)) (lf 3293463))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 3020251147) (lf 13825065014) (lf 3020251147) (lf 3020251147)) (node (lf 56630151028807) (lf 1022408385884373028) (lf 56630151028807) (lf 56630151028807)) (lf 1663147)) (node (node (lf 13624369291) (lf 11543085061) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 9371729702649489375262) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 1022438074980466758) (lf 121510062301381) (lf 121510062301381)) (lf 679987)) (node (node (lf 12147957909) (lf 1080958477495304236) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 9371981916323250487348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134155184308420) (lf 1153042460416114702) (lf 134155184308420) (lf 134155184308420)) (lf 1720444884832075838)) (node (node (lf 253969) (lf 126452897726564) (lf 253969) (lf 253969)) (node (lf 103916332548268) (lf 1022421578413490188) (lf 103916332548268) (lf 103916332548268)) (node (lf 811075) (lf 1153024870511509552) (lf 811075) (lf 811075)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 138550948364346) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (lf 15906480301)) (node (node (lf 43433863667727) (lf 13691297868) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719401) (lf 1134993975838244894) (lf 3288719401) (lf 3288719401)) (node (lf 44535523106831) (lf 1153002877862707212) (lf 44535523106831) (lf 44535523106831)) (lf 2072821)) (node (node (lf 204823) (lf 98964972421172) (lf 204823) (lf 204823)) (node (lf 3825655849) (lf 1080966172667314234) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 6789140491931134230550) (lf 119311441649815) (lf 119311441649815)) (lf 17249042672)) (node (node (lf 55528894341157) (lf 102265185058846) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148527) (lf 1022421578547707918) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288167) (lf 7674701319752812838968) (lf 135805324288167) (lf 135805324288167)) (lf 3391797))) (node (node (node (lf 598041) (lf 3359091) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 138552290541646) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270277) (lf 140752723509296) (lf 14564270277) (lf 14564270277)) (lf 16040911055)) (node (node (lf 5435957263) (lf 15435874311) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026295952) (lf 837764095133827116) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781587041621250719886) (lf 5682272792713718054926) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16577781975)) (node (node (lf 10404224882845061103626) (lf 1135006071070359604) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124558541550665770) (lf 1144027563506270286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 1153042460952985622) (lf 14564384921) (lf 14564384921)) (lf 3293453)) (node (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796044446) (lf 1022424877485293588) (lf 139650796044446) (lf 139650796044446)) (node (lf 66528037642341) (lf 8117504244514963456060) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3457359) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 112162266251316) (lf 11879653543) (lf 11879653543)) (node (lf 1017924579749298371) (lf 1022407285701640218) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 811051) (lf 8560262136579375169606) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 131956831289446) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458688525) (lf 140750105829436) (lf 51132458688525) (lf 51132458688525)) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 810742494416699397) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1144013269854765108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360086160) (lf 8117414147233648443406) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141304224522429)) (node (node (lf 105014032031895) (lf 112159112495180) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094124077) (lf 1135033558257041510) (lf 4094124077) (lf 4094124077)) (node (lf 2089119) (lf 1153022670817132582) (lf 2089119) (lf 2089119)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 16107044918) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1022424878559035428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584194637)) (node (node (lf 9887652990688889487364) (lf 11678048302) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 837756398552432670) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 1022438075651555408) (lf 130306155323533) (lf 130306155323533)) (lf 2007219)) (node (node (lf 47832447049751) (lf 810743599364210734) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 1035945568885194806) (lf 34638441930791) (lf 34638441930791)) (node (lf 134155184144532) (lf 1153006176934510612) (lf 134155184144532) (lf 134155184144532)) (lf 17249067247)) (node (node (lf 794641) (lf 8053882887) (lf 794641) (lf 794641)) (node (lf 138551150149804) (lf 1022435872064864268) (lf 138551150149804) (lf 138551150149804)) (node (lf 64328477483045) (lf 1153029268558086192) (lf 64328477483045) (lf 64328477483045)) (lf 3309863))) (node (node (node (lf 581639) (lf 3260777) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 13691027532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 1044959919260631078) (lf 7047028807) (lf 7047028807)) (lf 7584210991)) (node (node (lf 96217938927759) (lf 13825064967) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 86869472477214) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 7674638245168773726220) (lf 14027448523) (lf 14027448523)) (lf 8523817079)) (node (node (lf 3825410069) (lf 927840488345157684) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 927853680135880780) (lf 3825639465) (lf 3825639465)) (node (lf 16577650839) (lf 7674674279463350894614) (lf 16577650839) (lf 16577650839)) (lf 3547567)) (node (node (lf 88255274414894044227608580) (lf 10603986974) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216705583) (lf 1022435872199081998) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394310) (lf 8560226100085774745656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408183))) (node (node (node (lf 1253511) (lf 3375481) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 126458199326806) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 1022424879901212728) (lf 15638143177) (lf 15638143177)) (lf 1974385)) (node (node (lf 401425) (lf 16107233392) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 9371756733043346669614) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 1153003977508569102) (lf 53331750412361) (lf 53331750412361)) (lf 13872496543863466164312)) (node (node (lf 102815008776331) (lf 113258623778870) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124557991190806554) (lf 1144031961552781398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832722075) (lf 1153024869035114522) (lf 14832722075) (lf 14832722075)) (lf 3260687)) (node (node (lf 8486285992611741450374) (lf 131952938975276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228358201) (lf 1022438071625023508) (lf 4228358201) (lf 4228358201)) (node (lf 108807456308923179341512744) (lf 8560280145480326545468) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 12080414772) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 1022420479841370138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 1153040265822011472) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 16107110512) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458639373) (lf 1022425980218163268) (lf 51132458639373) (lf 51132458639373)) (lf 974965)) (node (node (lf 12013723795) (lf 918828890909671468) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 918833286473154612) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443482329) (lf 1153029266276384782) (lf 16443482329) (lf 16443482329)) (lf 1153060609204256956)) (node (node (lf 12819095707) (lf 113258624122958) (lf 12819095707) (lf 12819095707)) (node (lf 4094074925) (lf 1022398488668962828) (lf 4094074925) (lf 4094074925)) (node (lf 17114456223) (lf 7969930279830390702118) (lf 17114456223) (lf 17114456223)) (lf 3244321))) (node (node (node (lf 106501) (lf 3408225) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 112162668904506) (lf 11745452195) (lf 11745452195)) (node (lf 127008023060679) (lf 1022438072698765348) (lf 127008023060679) (lf 127008023060679)) (lf 8389501005)) (node (node (lf 112711552835723) (lf 12080701492) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 918821192113684510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 1022438076188426328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135256306630834)) (node (node (lf 118208171548823) (lf 927837189676056622) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 131948912345142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1153024868632461332) (lf 48934106488855) (lf 48934106488855)) (lf 17114718399)) (node (node (lf 11208532131) (lf 126452763656294) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 1022398488803180558) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076771388835266596) (lf 8560226095687728234544) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359023))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 138552156323916) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973352521) (lf 1022421580829409328) (lf 5973352521) (lf 5973352521)) (lf 8523735119)) (node (node (lf 7600770206283894702214) (lf 14362402902) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526761) (lf 783720901215895596) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 1153024868095590412) (lf 16040730831) (lf 16040730831)) (lf 8523800679)) (node (node (lf 5973155865) (lf 98964972798004) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 1144026463994642508) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348809) (lf 1153024868766679062) (lf 53332287348809) (lf 53332287348809)) (lf 3227913)) (node (node (lf 774711505958748292) (lf 10604183582) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 1022399588717477908) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 7674701321951836094524) (lf 1908841) (lf 1908841)) (lf 3178809))) (node (node (node (lf 1253509) (lf 3473785) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 139652339056726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1022438074040942648) (lf 13893214411) (lf 13893214411)) (lf 13577312605488510795824)) (node (node (lf 11879456911) (lf 1106040) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 9371783754641110941742) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1153011674090078222) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13872496542763149099064)) (node (node (lf 12550627467) (lf 131950321729590) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 139646433263712) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057741) (lf 1153049058291286042) (lf 68725987057741) (lf 68725987057741)) (lf 3227925)) (node (node (lf 1384489) (lf 11677384750) (lf 1384489) (lf 1384489)) (node (lf 516153) (lf 1022407285433204758) (lf 516153) (lf 516153)) (node (lf 131957033582792) (lf 7969930293024530235454) (lf 131957033582792) (lf 131957033582792)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 126455514972206) (lf 3288670245) (lf 3288670245)) (node (lf 466993) (lf 1022424877619511318) (lf 466993) (lf 466993)) (node (lf 131957033337000) (lf 1153040264614051902) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1646737) (lf 3391869) (lf 1646737) (lf 1646737)) (node (lf 26941189349415) (lf 16912449632) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695947) (lf 855787289937690684) (lf 1695947) (lf 1695947)) (lf 132507057660081)) (node (node (lf 936845489248256140) (lf 17046683653) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 837768498751226002) (lf 1035923578652721198) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178595473) (lf 7674638246268285353998) (lf 132505178595473) (lf 132505178595473)) (lf 14020088513050675347548)) (node (node (lf 4228112411) (lf 927843786745823290) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221098) (lf 1144052852273938528) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16980353229) (lf 1153024869706203172) (lf 16980353229) (lf 16980353229)) (lf 3211543))) (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 918844288368394372) (lf 1022438072027676698) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 1153042465382170712) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 10604290078) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 139654889193596) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 140752723673156) (lf 114912724082829) (lf 114912724082829)) (lf 974899)) (node (node (lf 10182836929063844724740) (lf 94566926286892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 98964100350004) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 1153035863346249742) (lf 14832672917) (lf 14832672917)) (lf 1720444884832141422)) (node (node (lf 855771350710796430) (lf 8926298208) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021045) (lf 1022413881831981068) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401323098192) (lf 7674692308155511570480) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 1022420480646676518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177901)) (node (node (lf 918828891648401540) (lf 12483338298) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189365801) (lf 963857189729648670) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898083468) (lf 140753059471464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566565)) (node (node (lf 963857191810515078) (lf 95666438078510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 102261293056058) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 6789095455934860443670) (lf 14564384967) (lf 14564384967)) (lf 17249059068)) (node (node (lf 12013887651) (lf 95668115193886) (lf 12013887651) (lf 12013887651)) (node (lf 4228243487) (lf 1022413881966198798) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563297027211302) (lf 1153049059767681072) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260721))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 126457662455886) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 1022438073504071728) (lf 14564270279) (lf 14564270279)) (lf 16175194319)) (node (node (lf 1140973581) (lf 1089636) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 810742497637990444) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893165199) (lf 1153042460281896972) (lf 13893165199) (lf 13893165199)) (lf 7986667575)) (node (node (lf 14563877013) (lf 1080962875541815348) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 1035940072535146572) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601495359512) (lf 7969930271034297679894) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195149)) (node (node (lf 56628540153895) (lf 102266124582956) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200551768223) (lf 1022418280415428628) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243913) (lf 8117459208518689669180) (lf 62129454243913) (lf 62129454243913)) (lf 3473723)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 139649654702126) (lf 7046832169) (lf 7046832169)) (node (lf 97322144410151951708749891) (lf 1022438071759241238) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 892971) (lf 1153049061109858372) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3506557) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 61026184060967) (lf 983140) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1022435875286089788) (lf 1679437) (lf 1679437)) (lf 141303419117745)) (node (node (lf 5570207763) (lf 1080950780913909790) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 1144009971320258606) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 6936804512115580141582) (lf 941365585509941392) (lf 941365585509941392)) (lf 114852565098911132447113276)) (node (node (lf 17044242358287) (lf 112159112298572) (lf 17044242358287) (lf 17044242358287)) (node (lf 855786745484361882) (lf 1144046255204073572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1761439) (lf 7969786164642314584102) (lf 1761439) (lf 1761439)) (lf 3326231))) (node (node (node (lf 1335435) (lf 3293529) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 14362001462) (lf 3959808043) (lf 3959808043)) (node (lf 56630687899719) (lf 1022413883442593828) (lf 56630687899719) (lf 56630687899719)) (lf 1071986468854513834)) (node (node (lf 7453250302387237781643) (lf 11543814188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 9371756724247253647390) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724033677) (lf 1044959921408114758) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586)) (node (node (lf 810731505810817156) (lf 1135001673023848492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 1144013269855305780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120960776175764) (lf 1153049057485979662) (lf 120960776175764) (lf 120960776175764)) (lf 14093884496544902529086)) (node (node (lf 6509813777) (lf 131950321729636) (lf 6509813777) (lf 6509813777)) (node (lf 138551150198964) (lf 1022424876948422668) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 7969849220534656024624) (lf 1892579) (lf 1892579)) (lf 3211559))) (node (node (node (lf 122887) (lf 3424615) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 139650460008506) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 1022431475763118118) (lf 4899528773) (lf 4899528773)) (lf 7584211047)) (node (node (lf 81604190059559036492267526) (lf 13690830855) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719377) (lf 1144001175227203614) (lf 3288719377) (lf 3288719377)) (node (lf 12322920481182758551622) (lf 1153003977374351372) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16980549813)) (node (node (lf 3825410071) (lf 837768495663366196) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 1144016568390025274) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 1153018271696814102) (lf 135804250415255) (lf 135804250415255)) (lf 3227907)) (node (node (lf 88253503491431971867082756) (lf 112160789856286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148511) (lf 1022424877082640398) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 8117423177522647384120) (lf 128108608413863) (lf 128108608413863)) (lf 3424565))) (node (node (node (lf 598057) (lf 3424627) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 139651802185806) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012101) (lf 140749300523056) (lf 15638012101) (lf 15638012101)) (lf 16040911023)) (node (node (lf 139277) (lf 15436144742) (lf 139277) (lf 139277)) (node (lf 1080961228892078224) (lf 9371783753541599313964) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712209) (lf 6789077437138304417806) (lf 1712209) (lf 1712209)) (lf 139654554501334)) (node (node (lf 1270031589404983306) (lf 1144013270325116980) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 94905178124558541550665754) (lf 1080977167783592014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311374549144) (lf 1153049058022850582) (lf 119311374549144) (lf 119311374549144)) (lf 3162383)) (node (node (lf 88859811120682653817520134) (lf 11543511084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019321196232862) (lf 1022425976996937748) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 62129454227529) (lf 1153035866433257532) (lf 62129454227529) (lf 62129454227529)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3490127) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 113261777895476) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 1022408385213284378) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1153042464174211142) (lf 614443) (lf 614443))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 15436021862) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 1022424880303865918) (lf 51132727140421) (lf 51132727140421)) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 810742494416699399) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 837768493180338228) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080978823225868432) (lf 1153024868229808142) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 139104664395965)) (node (node (lf 10671579287) (lf 113256409186309) (lf 10671579287) (lf 10671579287)) (node (lf 8389107771) (lf 1144040757646000230) (lf 8389107771) (lf 8389107771)) (node (lf 17114521807) (lf 1153024869840420902) (lf 17114521807) (lf 17114521807)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 983094) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 1022425978070679588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584194605)) (node (node (lf 9887797105876965343236) (lf 12080021509) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 9371783745845017919518) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 1044959922079203408) (lf 121509793800333) (lf 121509793800333)) (lf 2023651)) (node (node (lf 84022336846697872777953286) (lf 95666437537838) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 138546787385398) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 6789140490831622602772) (lf 1761367) (lf 1761367)) (lf 141304358887615)) (node (node (lf 1297089471254298640) (lf 138547391594596) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1564735) (lf 1022438071088152588) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1153030368069730352) (lf 57731139018789) (lf 57731139018789)) (lf 3375405))) (node (node (node (lf 1171591) (lf 3309929) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 126457528238156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 140752723427366) (lf 5436416069) (lf 5436416069)) (lf 8523735143)) (node (node (lf 96217938911371) (lf 13825531982) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703085) (lf 1144001175227236382) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 1153018271025725452) (lf 114912858300559) (lf 114912858300559)) (lf 8121147495)) (node (node (lf 5972893717) (lf 963869285229969460) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 927853681478058060) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 7969822184643240591382) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 99517413499043) (lf 10604019742) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705567) (lf 1022438071222370318) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394278) (lf 1153035866164822072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424567))) (node (node (node (lf 1384583) (lf 3408249) (lf 1384583) (lf 1384583)) (node (lf 130304812884109) (lf 131955757547606) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769540) (lf 1022425979412856888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129454063665)) (node (node (lf 663569) (lf 983045) (lf 663569) (lf 663569)) (node (lf 3557187603) (lf 837765192095285294) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192783) (lf 6789095451536813932558) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164280)) (node (node (lf 10671579275) (lf 117656670355510) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559979) (lf 1080981565830103126) (lf 105016045559979) (lf 105016045559979)) (node (lf 1663131) (lf 1153030366593335322) (lf 1663131) (lf 1663131)) (lf 3326223)) (node (node (lf 1035920284480454790) (lf 11543707692) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228358193) (lf 1044959918052671508) (lf 4228358193) (lf 4228358193)) (node (lf 108807751456828358694338600) (lf 1153042463503122492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 126455917625396) (lf 15637749925) (lf 15637749925)) (node (lf 11953940559313576148996) (lf 1022424877887946778) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941707) (lf 8560280156475442823248) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 138554572243056) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947140) (lf 1022431477776384068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958563)) (node (node (lf 12013756563) (lf 927836090164428844) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 9371864822732938641460) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836757) (lf 8117459183229922230286) (lf 14832836757) (lf 14832836757)) (lf 1153060609204125884)) (node (node (lf 105014031999119) (lf 1135020364721520718) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107765) (lf 1022399588180606988) (lf 8389107765) (lf 8389107765)) (node (lf 139652339712158) (lf 8117504232420335550502) (lf 139652339712158) (lf 139652339712158)) (lf 3277089))) (node (node (node (lf 172037) (lf 3473761) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 113262180548666) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 1044959919126413348) (lf 127008023044291) (lf 127008023044291)) (lf 8389500973)) (node (node (lf 774698310208405636) (lf 1089590) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 927828391100006430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 1044959922616074328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157)) (node (node (lf 711652314142883974) (lf 95666437914670) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 1135039055815114806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 1153029266679037972) (lf 65426915254295) (lf 65426915254295)) (lf 1153061708850118846)) (node (node (lf 11476967587) (lf 1135033558861054054) (lf 11476967587) (lf 11476967587)) (node (lf 8523341883) (lf 1022399588314824718) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1153035865627951152) (lf 1892455) (lf 1892455)) (lf 3408175))) (node (node (node (lf 204807) (lf 3285391) (lf 204807) (lf 204807)) (node (lf 103915728511147) (lf 139651667968076) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047094345) (lf 1022424879364341808) (lf 7047094345) (lf 7047094345)) (lf 8523735087)) (node (node (lf 7600842263877932630150) (lf 786437) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 9371729710346070769708) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448463) (lf 7969849200743446724620) (lf 14027448463) (lf 14027448463)) (lf 8523800663)) (node (node (lf 10268893333) (lf 98962757812231) (lf 10268893333) (lf 10268893333)) (node (lf 12416614568) (lf 1035940071327170636) (lf 12416614568) (lf 12416614568)) (node (lf 66526963769431) (lf 7305766419586253045782) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 810740302977712260) (lf 138549069316126) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216607263) (lf 1022401787740766228) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243941) (lf 7969849227131725791292) (lf 62129454243941) (lf 62129454243941)) (lf 3277113))) (node (node (node (lf 1384581) (lf 3539321) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 819296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 1044959920468590648) (lf 13758980291) (lf 13758980291)) (lf 141303419363537)) (node (node (lf 14026940559) (lf 16912449541) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 7600977388355065577518) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 7010510423617259749390) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1024123)) (node (node (lf 837756402512576650) (lf 8926462006) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399583387) (lf 1080990361923141728) (lf 103916399583387) (lf 103916399583387)) (node (lf 191321466445900) (lf 7674638258362913259556) (lf 191321466445900) (lf 191321466445900)) (lf 3277077)) (node (node (lf 2751782949) (lf 113261375242286) (lf 2751782949) (lf 2751782949)) (node (lf 516145) (lf 1022408384944848918) (lf 516145) (lf 516145)) (node (lf 131957033582760) (lf 8117504245614475083838) (lf 131957033582760) (lf 131957033582760)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p30849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5a3abc6ff0ead3e5e2d5865b0dca3e5a7ccc22f1f2b0f547ca4f9783d217127cac65f11271bfc4494f938d8e18e4384c6ff0e111eee43487ba9f231f5c4454f8f878a0f2449b4f8d845e3cb2385c6ff0e1539161178e449f17097c3174eb38cc61a4a449c7091d66224a40ac86910291f861e483bf12711d5e3ab87e09f1322443aa84089ddb1bfc776870890970c4c3e8c84b10d21f427c3c22b072a3cb27c2c04500920b8411a827c909f0b244274f8385e60d2419e4f818c4e1a5a7bfc7c30fcd1ef644a87bc9efb07fc62a4f699ed201c27bdc2a105520e3a7bcc0711ed202e26e9c6630bad36166c285b71ba53dde72e87ec909f08a414b4813909e21ec4094f7590d2212a3b7c04f11021dbc068475d90e61d7403847a1904206dc3f587a09ea33d440384f7385f22ce27acc0711eb2073a424c84910f6222a7b8c161011d3dbe15181f49edb209c3c2c8810f093d760db8f5d0f113dae414877b91061dea7b4c9a90eb53d9e08581389d4f058c09f47679d4e1d9a7b2c33f11321f5e43d87d690df21ec43786ae8f9b22243e6482b90e620aa7b1c7991ec322043b74f5f90563d76439879c9353220c3b349a7934e26a40474f5b80e207447acc7a50eb53d5e2b4875f80e21d7c4164f519ea21d727aac45d02b616942b485011ea720ac7a8c87310393d3e02b82c29e9b1dcc3d3c8730f4d3d2e07f808e9c6b38d42044f4982d2023a7a3c2e10cd20afa7a2c207039d3d0e208852c9e8318fc1d0870c9e7f0c1418184829dcf19c47734f3d8dd219ac39f4f3b8e060f444204eb58b0a3ad2411c87b1045210e42188169e7304140474f378fee1fa279ac7d910a321a44284ebb8e060f4475d4f338e060be41e7836c9127224c3f087298e021ca4353836c9e63225444987269e5f39744424f2d8e060ee475d4f2b820a145c794c08d05dd3c9e76c862e9e4b18dc7634edd87c619c43178577091a122c76e838e9d7f16ac75f48878796221a791c6dd0cae1c9a790c0fd01b93b761818edc9e3f18a42bc4f1d8866170a78dc6b5060614b421180389e3317fc78bc22106cd3c5632f872c9e27140c2764f0d8902160c2bc4edf9e1a0e342bc83031dbd3c46321874a8f2322043c84f0f8ebe01c2786c62d0af13c2e322869090bb1944393461990ba1862784c6471de3121c77848878dfe1b7c39547518ea2221a783c4f30cf91d5e3ab88850e113c1611f862e9e071ae41c744898912208a396c7010e593c0632e872c9dff221c44487ee9dfb199c74a48418dc21caa3a9c75310813bee08d81469df3194477bc6e10e4d3bd60bc838c85d71b3429842e985d602141744ef38cbe1c0437083db0e513bc6333862e891321ec44c44858912121401c4eef8e021c1c776cec51dd71c0436e86570e51171e2d585c69dd316bc33684410dda176a773c3e30e7d3b962d785b303e9216e3ab885b0c313b8e30c8885112a216a76fc305091a3b7a770c0ad02f63b7e24580388907120c23f80389dbb0c1401c4edb85ae19ea761cec311313b662d885b300713b5e36f8726902321a44084ed582e205d401c4ed38cf63b46443888910c53b3e71988609d9b193474a4ecb8ca23b2638087289d8f0b5c33e4ec59d66224a75ec70104523af2761c87b109d3b0611782969d7f10cc2e34ebd87920b243978eb1052d3aee17c836c9d730a6c30b84d09d6f08bc17c83748e4f1c043934eb58d9a1c6a759c89511091f0e43487c29d631f0c434889a9d5f01c43ef875f90be1d7a756c41108890a9e02d85c9054e07d2199c049042606f40ef432986521ad41994eab80b6085415181f2817f011413680be9d531dec753c8830f353a9608c86bc9d470bf41c34ea18a921af274fc04702ca023a74ec1bd03b9104e02e841308fa110a74dc5b1084d3a6610a821304f5138e271841308853a5e231846509793a5611c862e9cff08d473f4e8580b63a12749c05b042e023a748c117025d3a3e0bf83851d1b15dc3174e8b822e05940974e89846a1934743c4810c5d3a160fb8037088d3a0e2a886bc9d03119426c85149cff19bc15e4e7d80ba11a40474e7b84da0bba73cc0451ce539de2d786e90d7939d61398e6a9ce7045c191812e9ce339ac0608e6f8c9a09ea736c37902fd39ae02280be8f4b220c3d2402180b60082734c21300b606f40fb402183ee008404748079102201a733c7010dc20f743974e6588e6023a731ce610e1e21b644287570fc221b41b686150d5d3986305860f0d5e0db4437887b0fc9397e0b981770071397644a87e09cb71c0417c86e106ea392c39445139c9e169a286c50d010e144a72cc4f108f2128a72bc70107aa197c117872d1c960dc2721c5a90d9618ec7214e5585fa0cc2729c6210e4539463c488730ee51fd624085788eab1d543fa4e4f9c6620ea726c2fd1c8f15cc1c64e3f8d9218fc1d187088fc71c047238757110a38fc3f18751112e1cac396869d0c121c2271fc36f0d4638fa725c8971c9322243f14e478e021f84449836f0d4e1caa722c2f506d9390e0e685bc9c8313c42d34e3f86e2183c384436186961be21afc36101120d7a71ec6c10c7a1c2271dc55f0db238e636283570df138de164865f079210243948e358fda38ce44a88929c631b343914e2f8ea62272716c413089538ae23c8433099d17fe041808905dd17f62fe808d0bfd) (ReplayFast.packedGroup 6 0xcfa83dc64b0e3941e636a904ea0ef1b4435e5075a0d628d2839c1c90b7541c633686ed08821752837c4750c0d41b60e686cb0b7541ae1ee8840a0d30bcc437506787be3c52832c39910e5418e367871ca0c31b5c437505f8c1e1c3a82ec23504fd416e11a82bea0b308d43175057839a0c4a82ac3510df1414e0d88a82a0a31214317504f8e0e3b14395504d8b5e1bb435e50458d9218fc822504b82be04fa824c1e9052d411e37281e91f2e3cd679a833ca08b0e8c387504385fa0e22758c6611d614106121838aa07f08ac1cd8f32a07b20cc37c503b8eba1dca81cc6c11ef140de316827ea06b0be41b7503382c60512793c17d02f60e147935031810e109a817c4270a5d40b61648408a057020c28b502985fa0cb2813c65d1e0206347d050258ef61d62811c3a70e4540861ca822b06e1407e339862ea03b20cc3f2501b86f20fb2739cf0d0b0605f4739501985fa1af280bc23f07e13d467a884fca02b18e43638706a02708e47515011814239aa807c1d704f540361e58f00a01718fc1d08708a0130f5c11583711c961caa244c4890a8520f641e883b0ea238cc38390078c121c9a802c5dd08521752801c75b0ff217d2800cec50e113ffe0f284290bb53ff620884429e8b15f47bc84f11e8a223a7fdcf2f06dd3fe633586e908ce11d42ea4ff78cd61ba42ed85d50432181a7fac13f0ab13fce404879308393fc610c81f29fdf05941ae4fed863204ba7f5c41b100a01c27f4c8830dea3f9e41c88749fcb10942c1852c9fc70d1c1954fe1814a036a7efc75110ed3f7610e83649fb7046c7ecc161027d3f5e11286009fab1b0c2f086f69fa71d6c3da81ea9fa30afc160823d03ed3f3e0b2812e9f9b08fc1c34fcb85ea0dba7e4c0a501c53f1e752812e9f8b04ec7e1c7850e9d3f06324871a9f7f02947904fb7814a03727bcc57d0c7a1c1a43cc4f110f13dbe07f80e09ecf19242c4871a9eab151c2b74f458ea6169a7a0c18b19e93c7608d813e9e3718e43874edd8abe1bd275ec2230c093ade07e80e09d6308a430c4e8f8822111a73dc5e10de939ce1828f1a9ce306747474e63807a3de2730c23f1db9396e37f8e629c8b015c7db4e37808a39c2306c60d1cc138ae3808e36912b0f64758488981ee3d52441c6e31e39220632f8ebc90f70f4472d48798cb238aa40bc5ab102d21ce3818e4490e301447b3486980b63dba433c0411e89217e37f8f4090b305841ae4857879a3ada420c701108121560b28e72909b040473d43718e060dc22dcc5a90b71170e2d585c283a301040e841d38082074a0e7c041039d1076021841c8837010c20d441f8086107a05ac03d016902de01e80b6817300f405c413b80a204ea09cc051027104de0288136824f00fc09340cf809e033a069c04f01a5034602780d083db014c0f641ef80a607ba0f5c05303d504a601f81288843010c21041d580820752092c03f024910de02a84368873015421c443580aa10d221dc05508751cae380872a8b8b16ac2e247b991121ee2423c889108d20e644a884c9003217c40047b390be1eca3d4c85f0f511dae42f876a903f217c42a47c790be1f1a3bac85f0ee9203642f881e9017217c406401b90e6006a3ffc8730ffd1ec643987b08f1321cc3c4477d90e61df23fbc87310151f6e3fb87da8fa71fdc3e9461990d2186241bc86910cd103e43d840e906721ec43c47cf90f61f3a3f5c7eb106d20163f5880490631fac42c48218fd620c2407c7eb10411ff63f5880e8ff320e442b47c990721f223dac8390f691eae41c87aa8f5b220c419479391061ff23b1c8830f251d8644087ac8d5f21c4357440f8ff2103a038c76300e11d6e3b080708eb31d6c038474f8eb201c200dc74f00351fa63f487f7113e3b22780c7011e010db6381836c86eb1c0c1ba436f8e060dba1b9c70306e51c1e37f87068e1f1bfc387470d8dfe1c3271ec6ff1c7916ee2d485ba8b7b16a42de4fa980ae3ea2753c0591d4d3c8602b8f209ba716bc6e94f9b8c8a3e6a7a3c2351e8d0a9e10a82a6817f040405f4ead80ba3ab277dc0591df53ef632e8ed689c701742714e9d84263a72745c0471d153a460238e909cf3059473c4fbb813e39d20f9c05b03e507d602d81f483ef016c0fb41fb80b607ea223c05d088d112e02e844a888b0174222444380ba110a224c05d089138b602e8e2c83f3016c0fc41dd809207727dcc5870fe9031602280c48183011406044158b621052097c047025d037e02b80de81c7015c07145db8b5e176a0a0c0590281050e02c8142828f01640a3414580b20512070c05701c1036e02b80da81bb015c06e40c3808a030a063c045018d04fe02c813e8bb316bc2ec45d78b5e175a2eac5af0ba9076e02481da83c701240f141df8092077a0f0c04903c1109e02584269c7f1bfc71f4fab80ae3eaa7cfc0491f3d3e163238f849dcb016c7724e9b80963a6a669c24f0496334a7dbc0db014e02a43174fb5888e16c435e4fb38d7a04847d64fb18c561af27d7cdef0b4a37ca7d6c62b0c5202bc76c4e2f9b96101c6d648178cae1712397c7010cba13443978e2f102d3eae07f84d71f5302a406e4fa780ae016c15e4eb18cbe03347338eb105353e9631d81cd04a93e8e2d9862b03be09f27d0c47909e213426cdcd1b051a366a7cfc0770052077a7cec9df03622a1a7cdc6670a06)) (q (ReplayFast.packedGroup 6 0x34ac7348cfd00be44fc68988a51a5e11a430148a5936a1bcc68e896b0a560c3c675443d82c643ea14ec0531a0a39a467e80551a420234044829d1a561534223803502850a760298d05042e344c10c8d2f0112017c379896b061e33ac031c115025d017e02a8d210aa6014c68280551a42017c14e816102c63a146898d2b0b9e1bcc697405f8612002c02f829d025a018c67591b910510a7621e86d100a6341402a8d2117b646f2031c05f00c6058c695829d0ad110f621e80551a42119c23190cc887b022c36880551a422f6c08a843d1a260c64452443d80aa3484233808d0116021c368843c936b1bcc2db89b4a37f2004416495f861e16dc4af51bd828600d408e85d3088d10f60298d0500aa34845ed843d03ee00cc0e288a58aae050a21ecd2b00a6341402a8d2100b22f6c2e785d31a5e04743798143114a10f404745578aae1af28ddc79b23731dec0934e858116022474245d1842e07da271c11502be050a14ec0531a0a01546908bdb0b4a349c23284d921ee154c2718449006a00dc2e785d10286022404181f31d02143c3228693053a46b28dbc15f02c233ac1878d1283b706f40ed51b58d9a3d9a8d9c1011cd546c61818241070d3fc62ed8ff10ba939ce09f858f02852bfe27c84f715fd008e786858300460bf435a8e73084614d48d7c1671d2145863619160a35b1a1c341862ea07b0f144208351207a22628d5c6e11d9146a67988874a34f18e42f08fe2a33f16bc3769076940314cc25b853093ff467c4ff858f140146763ba879693ff46744e389ff0b2a283a8b8d0010e4d27fe36f89ff0e4e22644198a030dbe45cc8b88a0a93ff46744e38595141e19742c989fe8d370ff437c46998d36186c34c48838b56220a8d2d00b1da23b6a8d1cfdf0de9468601981f28bcf082c2f3519f938e46760d88a029fd3194c2d585e51fd1466e0b08144a3331d44384519788f2133a8cac5ed0de9464e2c38722a3231624718518f8b0a38c28c6c21b05cd462e8af86f4a3131bd47f385c2a30f3b24309836ca30b1bdc8c1c83310c9460616b82549db718dc76d517fa1563b228bec46f084d45ee2198fbd1136205426751798b2214328bbc35107723e1c7bbcf77081145d616b8408a2e7282c3618a04a2e3157c37c835113f945be328916d8daa1c9a8b5c22506c9454632886d50bda454476451698902459e24584269fc7226c44c8f75106616ec37b81c91fc545968ae889a908f211c43150cfa19e22628b1c5ed0b76457c37b51618bda16e28afc84710ed41ce7ba9072a2bb20dc33d515b871a05e41f851598d920e64384515782f23c328aacecf0e4d454e1cb870ca2a33b3c33c514f852a07aa8a6c30f039d047608e86bca297027407d8e6b0182438c06d914988fa19cc88f44c78c36189426044bf898e187c25f44bb897612ac31747a181ee1e8427d5147860609041c651458b8207b28a1c0f70f3a20740db84fb03021324871514181de00f40a981290efe1dac7878009016d44fe0b0821706c544f63c28761026e07ac0c0828501b544ee01e80f30e9d44e6077803d00a2042c89bc759226b1dec09251338c4218b4261513188ea180a897c7fd0f1d1d6e3ad87c98f920b6a2f7c3c907760f0459945e780a601040dd85e703da1d843d1874f0bde0742896c605225702242b75129820a145a893c0830add44962598516a247040c28a5121826e00540f5511f8c9a416288ec8050f053d6e08690e68bcf01042f385df1eb51dbe04d876ea237046c7534ed38c663b4a88cc4550eb9445e0828515011a0bb288ac6330d920e7c38451138c3e18b413d51118c961b3c391510f894e12d4317510d84120104028814f1e1d442e112906ea213055c085853d0275441e29086bca20b1204261510389b6037a880c11f0d7943fe08581248f0307040ef476d842607ca037c06d00d201bc0e787ab0f021db487ec127001e02d287dc54d028543e60868124a1ef13642a98442a1eb027c06050f38f561e02878c09301a202dc877c9a90ee143b609390950271034e04980d2a1d704440b781390f121e52874c5470885439e04a80b521cb05bc3c88764a1c7027407d80dc8e5338cc72e8728a1c31fbc3f68e491c661ca286fc70321ba18643f3889b0e51437635286ab21b73b2486cce4b06d9435e10d81de9da73b4c38350d5843a0772869c2f306920c4a868c3eb01b20fb2867c8330ded2bb657683a1169143363688532a1971b0c36a86f710fa21d47ba8e330b72182476450c98d4e0db2863c111026d43160b2832106cd430e04d80d0a1830acc1f850bf8cbe08bc44950bd88ba32da85dc165066142e66558c510b8232fa85bc08b011a0d925c2cb850bc22df2858c085216142d60b08364a167048401c50b181060d92777c6c11ddd42be1178298a15b022c1b24e8f88c63a3a855c833113142a60dd81cea14f09a40ee50a597ee0c4461f50a387260e744f350a1855203f4173509f80960114260504f8dc2413a84ec2fd21370e3480b8388a13308e41c550978d6a0e3284ac77b0f0d19b6336862ea12703ec06350878786421a848c20b1e1d3c0e1f1823f1e063b9a847c6c10e1542363b5877e86df0bd41c9836ea11708fc1c750859e1e4212844c6d50e55421e09a86e720f942164168566a107192c1d4871ca10318f4386507f8236050283ec34905e6) (ReplayFast.packedGroup 6 0xd9a8ebc08b011a0d9a8a8c63122a147062d791c0a39305340a98c0d00c62fca7b6c1391eda15928e0d1c923fa4802031c15f00c54386077809503063e8e05a8e578ece06da67ec46b23c5281e2d782250c06022c1b3442d8b6633f21b7c36f085a281c690c5af1a41281e72b8a07085a0dbc1d5864b1f46438463f83571435438611090c506ce022c0b490e10e2a478c90950e18d6614c27d1c62b0b6609f467e91b89caf281c216836f075609b41af8e5696ff3e8c5bc85ed16fd3e8e2f085e516f5395e2d791b91a4329fc2f08a80940f10b41b783a90756188c31485af0c9617f45038603011611cc23783671a421c5434b826d0982395c8f78b1c9caf32ec6538499177534ae63c8c7509322ea2690c5af0bfa1774359871b0e823482503c5af0bfa1acc3258a070e361d046954a078b5e281a695c36f0bba10b41d483ab1a4316bc5408a7f14362a2452186d70d860efc1ab90cf1dd5281e2fe871523b1281660d8c15061e2f7a216c5af21c23484238920b085910be26d8444885b1acc32591d70e364384690847106de0eac2d785b30b6247040258e9b0a46123c257842d0ade111c502808902d2077c7d1868f23fe2fdc61f91cb177232bc63f8209228210bc50f442d875634848eb90e1238211c474d84af00961acc325871b23c20dbc3159215085a1a3c7d1827d043a16bc0d891b913b217844eb4a058b5e15bc50c8a7314ea05a41ab85e118fd10b61d58d2123ae43848e084711d3612bc247852300961acc325871b23c20dbc1d483910b5e16c490a868f0e82140c222854b1f4618ac13e821d03fa01dc35b86bb0b5e1acc907842d02423ecc76c80d72372480c50285ef140d10b60c085af048e05ac0ce819b1a56395c5028bf7177231a46578bd902a603c4878842d1cc5395e54d8a471cae281a8e0c6b323ae34841d586290a6a059c8e05217829a04e290ac5150b2e1d2a901c5af140a2a6c5238a07143e197c36a9202a3af438469084710c960eac8f0836f0c461c5428f85890a2e1a4c13382e323ae48460b48366a3af331c8ff8c8317f231048eb830f1439483e02a8051181148262038c5ea40f101c5f24d21a1c20dbc690808d08e611ac9094d218c960eac87091e106de188c359920f2422482437992151a4214b438a858923e6471428b4d218c56192c74d8589095e34849035215a4121bcc35992131d36162429890c5240d484e359852d0a661c5486291f2a4230dbc870920f075616cc3598cbf23fe48440ef92130d1e478c8f990c50a65484e311862b0d66192c349827d0e2a14b42578e9aa4230dbc870920f197e47fc1d586230c521acc325808905c61a4c38a91c10a61483e32583ab23c218ac2d786b30bfa1a248f586030446478c8da808904fa14cc906c0c1005a04ba905c5fd0d1247643015209a4121c5466352098b42330a903c5a118f9481635b85af0b6215648fdc4d9088947ce6638cc10de6320a8f7c357190543861b7864b23de43848f985af0bfa47fc66351f38c4616bc348869705c644c2870d1ef06de0ea41d583910c4616bc325871523e647ec8ff87410d2a0b841628a051536287c5238a07077e197c1ab822f21c210228ffd1ff240128162f086d7143a2a4c5228a050cae0efc901cec91c9621ca900c5af152a178454651ff8b5e47f62f285ed151547ee66185a3196d47e60d889daa3ef16bc2d981f6a3e716bc2fe868b08ea180c11291f318fa168c63c51f3a3e647d62038c62a3e7168c89251f18e721d2a8f7d1db0e2a47b68f685a50b4632f28f6ccb50b4232ca8f5c5b323d3087c0ef51e7843e09f28f2c4df21c5478e8da8e9aa3c301ec0428103020a3e8a7ebc5af1fae3af44da51df8b5e16c42a38446a3bb0a343ad51d1935202d245cc8b9117a023a1b7c36f0e2a2a143258a8f23a216bc8eb91d90c0611d423991db9982169465d51d985c608944da51d78c4616c43488693198e099c62085b7194e475625691d388d6109a8e8c5af0bfa472466351c585c60894349436f87520eac359864b0e3647143a086290b5e2a945118a4b06de2a5a8e7c629239b15e44afc04712bd4716359864b0e36471454251cb987e2fdc1878c7ea38b1d2c8e291c98b5e471e5478a9d0bbe2a5a8e2c5af0bfa330c0d885a10b46277465f8cb70b3a166c23891270a29108603888050841470e2d78a21143e177c50e51c1825e045c2bc51bd88d6040c2578516a37331fc2038c68a36f30c42db8c74a24b31f42038c66a1f72a042ef8a82a19b040c8924e8582d2023c690c2211a4134ae311862b04fa0ccc15d4d21843a09f268ec1030a1d33ae0bb8cea99fb08740ef4ceb82e63b6259cc6cb0b6e0c4a4dacc83080e31b24b5c2e10d25257e08b809f1db122961dc8b3886df1b741df86571d92225c724836f02d615e23afc4730d1a174e08285148aaf194436a8ec8806701440198cf4853b1d7c2b2405f8c36188415f403380be014c682913f1a262f6c02a8d210066174c14e811d0b9e34bc1998cfd0aae34ac379896b236e0c3c0978cea8aaf014c6828bdb00aa348401985d3053a047421e429d80aa34840298d050066173c69785d300be2f6c35a913f0666344c67e88a51a56441c2928d1d12be33aa019c0531a0a01546908bdb053a07dc01981c5136a155c7428142936b015469080531a0a0a740fb8033087a))) (q (q (ReplayFast.packedGroup 6 0x4b9a302c18f0c091ca61ca87289ebb04447ae52dd8daa4b72962c111258944e60a69138a2f7045482551318cba45ea896c2252261437623a912c8c23184486e532585f24c92984c46126114c0e0aa930284b7055412d52c781da4b1a945c0ed25154a1622d928483eb08640fa527b82a249ea970c48b25c149160ff9244a393056c8e450e1829a43828e2c647238949761a3925ca29b054c09250f181ce43c28a2c20522893f56104914c8b5b1b5c7ea440f8b5a103a993c21f262d4c5626f93149ca70e9c729529f81f64a7a854c1ff2151458631891609107196444140d381ce034a853c21b214d205e36e881690e3052c4384869842a21a242bc70310ad21560238854909b088442644e1813a1382934c0fd24d100ce0278032a40703ec90151918c9246427fec4631ff93ab62318eac9d3b012474e4ebb8ce6036416147e987a21fa475d532584560f441b6487387260b444395323873e0b447c49114a5f30c0497c51aba00246aa971c3510ded3dde79b92e29ed7055c7b5487387763ddc439505d85c24172990cf3711221c2a98fce5d06d9418e1d5906289a7182430790da8537033433083df1d92226c3e188150536185c2694f4984423d2298ec2230c0d4c6e08180c690a71e4c429531988ca1364224531788de180a98ac1a11edd4c4e10285b7262306ec0e8530f81fe137c986c19b1f6d05760ae875ca617191c34a530982ba1bcc2b4530780861ffc3ae800d08354c1608092de80030004001816ea6070c3c0945301820612cc87a52ff9fee17f297ec18524c539961118e64a5f702b4055862ea57f040c95f52f985fe00e297bc41121d14bd601b81dc8edb06f43b652f389be4bc607f850ea5df199c23e92ed8c8a18ba975c17b007146fe8df841a9fbf0e7c1ab8f931fbe3f528bbc39522ed4ba615080fd1c89127e23c849ea5cf0b4433d52e588ca1112893c52f0a5a1b447484605a512044430242c1810e449a15cc2c10c4e0ae214cc6550531394e75186cf1ca54b8e44f872ca5b74b6c25e45bd911a3dd42de52e1806200d40bf8578a5bf027c73552dd8d8245c243dc22f10f54b6e3268e6b097d4b660b787910ef1491e0859246a1ff052c87f52d7a33e04ba96ac9a9255d4b4e12381e0a5a3126c967c09301ce02da966c2630c5d4b2e88780c09caf03bc04a8e57016d4b26233808ea58f026c94552c5812a00f407b814d030601443a7879102dd43de23290f6a3cb06848f252c388ca136c22152c186120d7a95fc4af01814af6787879f036d48c60819230a577137c07f80dc8507063c0b7427984f2188414152b9a25e10e2302ce51026d07d62e481f50cd2181289ac567226a20a28dfd1bf0ac946ee8dd81b6a56f05a41b252b588d2111a959c4b701814ac6257850ea55f025405b52ad88a210d27aec14d03063d7409c5271844a023a923c14b24e2491a955c09301ce0342954c1691d254a9e26484faa54b066c8a552a382163aa2950c09d01f6030294fd0e307c2480a94ec1150879446608a81429c6f11c42b74325813e38da183c055223107060e08306862f0c9418b86bca237065c88d50fd935243f294dc49d016d43a623884d921d14a6640e881b0efa26a40939297801e02da94ac055081a3faa949c2250c054a461908fcea1f3054c87c528f86423a2a050c0a1014618ba946c295019d076e10981daa51713340685289831e430a89bc03f226d4a1e01f815708ba44da942c40d0b8210da7f0c1991fc1138607d8e6a89af135c270862ea50711c428b52818f262022439c393077621ca93fc6c10e111ca61df822b0e5149f637083c5069238d4764511187564442150c2a1055a18ba83fc19720fd49ee29e813884b70434187812684a7094c307825a9ebf06dc7af8564a4f301040a8805108c2424293bc14d0222060c7ae81369ed704947b58564a4eb139c221527383fe06ec0e95271a12a0492937c80b1e1e001c21a526d8a2a143c935c645098949a605382a101bd3aa60db8ea90249499e23184e71ff939960828e64a4cb010c22c8f0ea4c7026c067526193c227341ea89c6a4bf1b3c0ef525da4a20ff4644525b84f60a0408080c0a4b314f4608525787fe0fe462d525588062f9a929c0ef0171494620183f918e5493e0528ed8a1f743ec53f524d984a16946115233a46630c4638831117cd492e0748bd2a49338cc3954b238b822c8a923c10b026d48b62ef8b669efb48b46528457196d30b66168f7d187d491618890a8a4871a2c2fe524182b6054c5f9523f81f6027406d436f8c961acc1b785850e4548f60248045050148ee2018c90a47303bc91bc095016948d691a8c71080a316291ac403080e316a86bc5b321ad48ce9198be906162f82919c30d061e30ca856c5af044a42b430152318966030285dc35f21760d92616c20b040a30b2917c043008230d2916c45f08b6327a7acc1bb1eb148ae8558eeaa453488c3ac522781de03dc5d952259a422a1287ec77b21f9488e3bd8128a443295c2f08a54a43f05941b2521d807e010c5f6521b804a01cc0605219864610b290ac22106c9484e65b85a5197d482e0278bc4a407027406f52019d3207da8eec67723b9310e6218c6904023152621c20f040a310a8ffc4051921477e23391dea3df470465b51e397e616945f84fa381de02547d151e1a382331a8ecc0850106) (ReplayFast.packedGroup 6 0x185c397524985f20f449245437846a0af22ebc6ed0cde175a135c25d04d618baa1ac6630bb121ee32f887aa86708e4173543189a64002a17c5771e4d41663399058a07f11cc68e470f873640fc797870e908f17b442351ab8ca246aa9c1c66b0dd24e0aa16c7cf0625427e322804b008a4f5c84f443f887e176aa15c6330e0d50a61108e9ea84f016402b81a6a84b012c02284c4a8474f9c393437587a20be42bc816b06ea1caaa10c1e90fca1f5c19e500588f219e480284cea83f4a8413e505f9c921d4482f836ca83b438c98784c2a83705840a1541988e6143a8c5c5ed231645821bace4b06e9505e2d785fd198d436e1ea865f045e436aa0ad2fb02fd216e330847910b5504e313827ea823191c13e48178bc2205a32bc64704fd171e32b85c69f2b0e6c115863f1f29503e2f68b7896431acc74e832a963b2c8458e540da816290a3f1c3bf0fc5502e1cb8a86964b37cc6fc86f31b952c8659284f316415026062934f014615e2a03c6eb0d791ede39487b6a80b190c3a0871aa8070d5c36a86aea7ef19049fb431b86361af2824c2290592412284dc5732135500671987b6a7ff197c9f253fd8092011c19853f78cba11e486f53d98c7e4cb277fceff27b14d260af9348a7c70f145184af9878a0f2457c4f11a7ee27ba594c71f1e221c8a58bcb29162e0e7c5a44aeda7c62bb29fdcdd10e2a373a9fcd3dd150d4fde1d08a86a7eb05e49a851938c921b3c1d39192a7e7197476453f18cce140c34a46118e021842924c4d326592e16924887497072e145c153e78cbe4f9a9f7c6510c6640029f6ca87202a29fa9f5c6691d111abe1ce8e2a8c2b1f9430a46118c221abc4378f370c2b22648c346118c2a18429f4c65125b94f9e32e8b0296530e5c1c98b289e0b19a478253e58c7e0e84800532b8cd24caa93bcd1701d249da9f1c397072a2bc29f0c17d02f63b629efc6711d113d9e3678f66a7bb0e7c50d53bda77a0e3a9edd05514610dfe1bf862ea64308bc9908f2ca13f0204025804500f649b484f53798c8a140c9bc53d9874240b29ebc50308fa13026dcc5a31b714f5639c81a6a7a73f0c09c53d18b3a27329e4c3a727914f3e1a88a308b770d5c2dd4fcd87c63f329e6c66b0ba94166325836f20b14d861689360a7970b449e5487386ae21ca9e5c6550cf916ee1ce85baa7930f8c9a550558db641526a9c1891aa54f1e1a88a3aa0c307946e945ab8b5641829e2c2070eb540b61e0902ca78719a41f853c1873e289a9dfc3970dfe0ee417c86e70c1a21b438453bd84720ed21c5c38f07160bf41da4da3a74a368a9ddc5b708394ee622f92bca76f0fc480953b5847e0f841c553b385fa4d429d8cf2f20154ebe18f83ae8f8f0b6c3e3878a9d5f3abc1ad539da18605649ce53ad86920c529d5c05b00ba176a9d4c62d04f91ece0f587b30f1542be16886552732061485753a78ec605b29d2c3fd1b6145d68058eff22e94e8e7b181b6a743043409351bb821a054c8dd539f8bca1b5c37b5175874245d29cec45f20754e6e279849ea7330eec1178370a03b3e1c80e92e2a72f10cc70a5395877240d29c9c653271d212e33984870c5d1a9e04580890c0d16ee31b81cd0bda458c2dd86a710954e4631885ed0cf14e3e2798678908f45844238678a71b17fc90a53558c9e17949aa538b8cd61ba42eb53898eba450a9c3c2d722ed4e16024804504f14e0e0f285d6a703124433e537f90664b8a9bec39513f14dee018803502fd4de623e84c29d0f191474350698db641a29b6c6ed1ba53b86044808305cd075e9b681d71dc23c9a9bbd0b105cd4dd611082e6a6e70bcc18a537184720bf41d2838ca0270e948094f078ca63c1a7f3c1e91fcd2e562f68b94a1170f8c8454d638866358a8b1c63122c54dbe05080c0a6db496c04f8280a6d718c42f6916126d3211c33d53678202031a9b2c61b0c4a12f29b1c75510fd4d8632a867aa6bf0f849a5535d944e0e744fd4b4180e2203c27d4b15962a2cbc1a48b40887f017421f8038a6b7088c1774b8d8bca2e32056c0ad013e130a58ac35706a22c529acc10505dd3c8615d8f2105853f9e36b864f0bca17147f386f6a6af18dc12b53559db6460c971535386ca0cba9a8c23f07c20e3a9a7c09f0189459676d885b10c141ce2f686c30c6245942ab82c5113641cc13d534d8c8e1a5a807c237201d4d2e11f8ea2a69304540a052e78d8e4b9c8c19340a5cf17b497353478dc238cc72e8ec90c263cb29a2c4810c8a3c9a9a1c6390d8e16ea9a0c5ed25c54cfe44c87d7069e053419f533d890e3c9a973c65525cd4b8e36d92e29d9b1204766533b809201fc023807d06ca0ca299cd0bb06554cde31885ed1eea20dc8b084970cf13cce3848f2f1e654cd68b286d508024cc2999c23904f54cc62f690cfa19e155a8b2c6510c62155c2f69164a65f19441ce82d724f93e961ce82c904523e927cbc397045e3e4c7978f2c9e6b07a479a85e11f2d4cb61cb8709110a39741df86e11e5a184c800531f910a184c98f532b846a191c31753298e124616762906a9dfb191c2438efca2b3461433d5001a0023b22832d1591e5e4192951c34b0db61bda8d5c633235546fe22c91bea26b0534951415782ae44d294ac44f252949be02a926ea07b1b5481e4ea982a63aa27f4c6e31fd13ed602e8fb48fd31b843f452e78c66)) (q (ReplayFast.packedGroup 6 0x1448589070e06407482a85dd08c2157c7878a7d0f164db490b8a9b022616aa1bac00506ea1f163618a928c2f19a411a82e1283d0dd6a29864b06de091c1a883b9000a0be41b486db120e242c5449455144e0dd433a9025272a3e34796816b141e089c30986171e1a212c52f8a6f09e21f140f2833d0fb21f543eb87db102a1f343f8887f1f42133c18a831308124b8c074845502a64f123e2c2e10cd20af43e281a507d940961a883b905f21b6c3f28e5d0f9e1f5c41987ed062a0c4c19f90550812054c0858125040e158c0da902486eb192c1ba54558b0a4442a29c64b28a30e448c7544f9ed248e2a26c9fb27622a9a7cbc247000a3cec1a883b905f21b6c483890b154e1b049f993bb0faa1fbc43b833f067a1024971814d040203d4230875b1f2e2a4aa25c00515422a9c36093bb10ee4d04549400395c6000c14e5449800a2a849c389faa88f0e544fd541fa83e0af2a22c10b226d4eee1cb93baa7634ec47c35443a1c609f29f9c6c120aa21dc9ddce490ea23cb4307870896431aec590537d88b64eea015c39726f9008e01580228dbb1b7c9f945c78dba171a9ebc64527ad41b631d906ca34f1b1c8d34fe38d863f8aa20c6450d2550fe3258e30a2bf18ec2f0906d22be16b2a1ec153226d508617c94211f194f36238850e9f831ba49e6470f8c7e1c3a367c6cf1f8114460458510a87719d43a654398106143a9fdc58b14dd4e4641b92a2a67f18c48c1c5ed12b6460c951451181061442951c65309ee19e28f4c64f0cf1465e2f68a92a0a3026c8285195823a04fa876c10b21d945ce117836c9e0f18d47835161800a2a827fdc65309ee4e427b6c3971ff61c2a79dc397154d0b6e230829c800b3cec002858505b5001616d80051eda1c945944f6d8d9a0b6e7b6839705b545462ee936c9edb3db43618a909edb2264419905525c617743eb83d105f21b6c1a8833d03ca0cfc3818a910b524d042d6886f1eda14e453d4f6d9eda2a7a86dc23703e5418e1c98a24a0b71044213496b8c8e19a44b55051831e43aa81ac66709d93db69b68a989d1313dc33e4e7f89f218d433e4b558ca219e2574c5af0cde3a22573c4f1232d2b96333905095c705447b6434580a601441a249238da214b4298842512452b860de91e88e3f1b3c38f4adb8d8a4a8a1b0c55f06c128368b0895b082e25962ad852c92b71b0c8ca495990661852495c4f709f22d52492c46d0a69248e096808e922b105c29a482f8c96418a002c00507220b6c7ce8593030220bc1c883d105f21b6c48a86150fae0b6c86d8005124619743f48ec90466226c44b889f102a39243aa903502d63c345068a5d06a24cfc7d0833f067a102487580c903ca0b1443c8e7f1531248e1c882db000a29b2339c67320b5245e2af85a6922b00141c882db150d22de230875c905f0014a1d47c786a20cfa3e2c2350cd20b8415d40d588e63d1c06a850e85b71b6c3609248800b00143618ae505b60eac4f842db8e4a0b6c3a580050d8a3ad43258ae08c23179444143758e963ad216dc00507220f4417c86db0c2a1f5c86d8ae50c220b6c33387c507560d4419e81e5268e1fb40d88409058a45cc4e280d906e91f1616d86670c222b9400286c50d860e441e882f90db618543eb90db06a24d1c19e87ed03ca06c420482c515ce45cc4e482350f8d0b6e3088ae50cea0e441e882f90db618543eb90db105e0eac1a89347067e0cf43f6805103621024100814d01ea0b6c4f588ad0f8a19743ad8f610fd213d411980cf287120be3088ae50cea0014362839107a20be436d86150fae436c48a8351268e0cfc19e87ed00a2079420482c50402053407a8a1722e622dc3348235105d245633a83d105f21b6c30a87d721b62b8c48a8adb122e19741a893470cd21fa4764833d0fda089c99f81e508120b1410080f5105f0af43ad80c909ea50e21bac2bd044e0dd23e3c0d9057918465728611075627ba308c0050d8a286a1bac585090e0dd2002c39107a20be436d861510661f5c3e790db0e4a0da4366800506120d2c9518315062650f41af86f9067e0cf410281230216052c0dd855f0ab614c42bd93fb075a0fb4123818115d204e2002c3910db60f4417c86110c2a20cc3eb90db12462b941a8934720aa4b8c19f833d0fda11841028051022614e40a8840901ea1f1c1d58005036204e44568fc2800b159414e882f000a249449547c787a20be44918ae506a20e449a387ed081203d416286db0c2a1f5c19e81e51066415419f81510c2214e402892e3040a118486d872506d20d7c4ac87c70b4a16843a586511bae4fec8da87e90a1a137c1f582270ce60af24acc565053a20bc0028965124b1ed49cf81ec92470e4433a8ae512461f1e36d83d105f2184430a88330fae436c1a8934720aa4b8c19f833d0fda157c1028113081206c490b80f50f8d248e57283910db60f4417c86110c2a20cc3eb895907562494491915092b30e4436d83d105f2184430a88330fae256c4ac915186a24d1c82a92e3067e0cf43f68461040a14e40a8840901ea0a72574c78d0f6a1eac0f685ad03a12b961c893251e6e227c79d4ae18b0a0f4436d91b51d6a187c321837504562ba45728ae715c213e48a8543d87221b6c1e882f90c22185441987d70f9e0d2c95183150df20cfc08584610a723daaa1dc369076150e61e8865d0fd2) (ReplayFast.packedGroup 6 0x53fc311850b1e9240925c1c983215a1d1c6638b83171a538ca7a83649e273c4c230845f19653c4e85e8cbe938311542298cbe934716c48ea49a1996e1704627494b9306174485686b70c4618ac2d785b100f201dc02c805700ba270421391ff256e1d242ac8f13134626842198c4d1296167c786819d058547fe8ff8cc68b7b18e436385bd2029542622d84611941541e61a9273189553ee2d78a9a8ba316bc2d985d0888b16bc2d884470b1611124c1c983292f16bca4b51ff98ae17046584983a15a1aec30e86b3198e260c0b4835f06ca08743a391ff0662147c39151ff8e2a53ea4c1d1ff1305541676a9350a3ff42b41108c6923fe42b466395050d6614cc29683210e2a0ed2a82d0ad198e0dbc3a354bf8c3a18ac91e8623011e0b9498594bf04f5540e4af838c93071acc1b281650a65252e4c189c103d2252aa80d0ad29ff1d24a7eccc7171b2e3455054fb8d6614d4190835ea9f31c543a154f7998e329c2db8c409dab05c40ba8ed8955b2bec1e18aac929318ac35d85b30b62252457d894b07722bf476a838ea9eb16c4359808b02ca476c2988533095a109aa79c47529dd53c6311861d0d261a5c4da9499844a5262a77c223290933f63478cfc970716bc5c154ed8b665292a75cc391746126461a54e9975e126c64f54e783420382a72c7511f25538e31185b1011a08848128426a9c316bc1129316a9bf280421354dd9756322c24c8c8ca9b72ee460890e1185153660ee831f04fd535e36b8fdea9ab2feca69c1891781306660a8c19049a2e82a66d4cd080631fc3458c82a9a311d4a4254cf842a3b92a66cc910d16324aa65c087010a5212a64cc67187a09345db54c798b230c41268ba8a98b105c29954c39792100c5e554c1988a170463b54bf809218ac30e827f03b2040c04754bd895e109aa5dccad0b4632a2a5cc5af0b62153422354b78ab614caa5acf891f2552ce315861d04fa0b841718ee4a96303ec04754af89c20af2a56cc4118da09345dd54ab8b5e469604380850c013b4e363864f23492e5e32786c71da52e362d78b8d0bda177c5cb4b8d8b5e2e345c954a98cee31b2596c6bb0d660cbc2d78cc71882320c5fc830f1659529e08a8fac84cf16cc13394a584360772a51cc3d0b6e328aa27cbaf183e03bc0a9944ea943003c8a6549f89920382927c11b249d52762388514a93706c44f0549988e65212597c5831e1a120432284bd098a142c96f4b2d965e2cac2f08b2ca92f2a9454985e11535525631086270d253d2e2388f4aa92718fc93f546b9c4e169471053bda77a0e229c8c3a3117138762d185a11c393c4e333805d00ae11f4789516d8b1a15ba73dc6d71cf5457632e916ca2b318e479185df2722226a867c6431d6919ae33586e927550fd636086330ca21b54a3590cf07ea0fdc8ac50cfa8d61b0431986510daa155c867889b08024572a35c6330d8251ac93f549188ce10f42a6803508853e0e37083c51f05363e1488d8ea91f1c543a6548d880a0ffc6f152c980ba4b22a12c62d0c425092a45c64b0e4552260b0907ea90f0f54a10c65f112545961d3934aa12f192c1d48239212e1c8a771c6df1d913afe35187088dc71b8c75f4e5b8dca50823abc401052d1aae31b91648b5316a431c8ee31f251aa63ab83728d3f1aa434f86a50d56396aa42c5af0c054cb6363932ca1b30efc449c893290a1a8c86c54859d921a74449532587364c92a41c6330e11461e17a9186a903087c0ee547f860609041c7547d9aba062468b4d0f9a1e06246a84ebf8cb23afaa3dc6df22e14c8e1e09322a863027c01c41d7874a075a98fc3bf09a650c498f8708a8f33cec52753fd8da20124023832ea6a71b4403f8049008e01f49a941d78da20bf49fe81d69e5f3cbc8b94e6f84720e9473754779a2606246ac547580a63d62785c6651e154fce1cb93f2a8e70ef436d82f903061f1a8c4c6d9086619648c441d783ae4dc276ec6d91db94e3e329938ea8e3198c7f8463b8b5218ea82ec64720b951be0df824483af075c8094d8586a23612a36cdb50b6e360240bc88d111621444198817066a16b28c4c5e1231148ae1e2922b25c551ae32886d5111a222c4428837106638cc33d86f707f6155a9c7c5ed271d3ac60bc87f48c7718ec758536d87960f144e5429b8cc64db42ea81e5053551a60028a38a8cf1b548b790ab12b50a6e214829aa8cb0f243965463878a2102a30cec50e593c561e48f14a1931cb439586132191517e54281b10b2a27727ffc5df15b115167ff8544a8bb1944396545b84560e6c79952498dc2492277fceff201551663348e86a8af05e49b841d7870a075a2e3c05500a6171aa29c6451e092e462f285df17213c1e1688f06a4e311cc938544d86ae1b1437b544b85ae3c1aa24c6df10b93d660ff8f58a2431e243d89120a85b024c067541f84da4c129e2c0531e1d4e56236804b00ae03f47a45177875250fa84fc3c3155d41161ff8dd0a04b19143a38692a03f27ec0e68a92a03b07a454d4f978902427a7c6c02d010604ba340c681014121261f88ea28fb7157c7a2410f821e3aa23e6d04507460734a16888a8f8b08fc80f45aba686212480a437586ea16ac33a8005154e3e5c360944c8b57512c1bac375000a512454489fb03621f140d9835105f21b6c1dc8f870fca1f5c19e81e5067e20cc8bb82d305aa)))) (q (q (q (ReplayFast.packedGroup 6 0x39406d47dd8bc232923dfc34715be1f7419c8c0717da30d418781bb0d761acc1978155243a080c0298aaf06a2329c588874f1eb21d8412381ed0f7e32942e08c9d162a11942338c9f194216945934b158b5e16c42a98446962316bc2268af71556329257bc44d2a121154577d4b919392b7e35d86b304ce0cb486b47dd97da055490e820303ca014c61a81bb061e07ac3d787610f4a1f74a83835b155e2b5c3a785f119492b5e2d79243194d2abe07a8aaf18bd2ade04e91b2955f100c07480ef19162f3c5d78aad813a02fa555c2230d161802507d219085a2fb418489b982a6049a4b7d4ed048e02d24a5c2c31e9e0afa4a4c3c515ed0c2e63f8c3f06163242499c0e901ea2f1a488d25124ba31c22dac5e10bbe2a721fdc183030a2efa1c3c3fb070e2bac7a78b70870f16d41db86230c56283c1c38aad058625244998a3b12961aec1e1893112222abc1c78349249e300419d8c449293188c315805700b60b0a1c3c5b514760e1c49983fb12960ee458d8b53073e0d241d78c70870f283c2da83b71292060449983fb1476252c31586bb0c3a16bc1c38b93137202040258049008a25bc1da83491f0a09f48db8ebd18fd283e51d83c10b6924ce51d85b5078224cc2da83b712922ab2499c3fb0b6a0edc311862b0b5e24cc73482bb29da0b843a2901e926728ec2da83b71266404c1dc8a4e9267252c35d86b3065e0cac1fd85b5076e188c315893300b63d3c15f8b0f071e0ec2499c94b0d761acc197832b07f616d41db86230c560aec1618057141d24c61e183b9156d0fee4988a3b0b6a24cc19a83fb18ae3d3c63649339262252c641493186de28ec2da83b712961aec2d78b11162a24c49fe83a7148e2d3c57783c307822adc57e89331556099c5c64aab8c5616bc5558f4f0f7e3aec63f94c11d5a46da555c6230c563a6415f493396220dbc58a8931074e28ec1a88b5092630dbc4988a3b0b6a0f0456f4931962228ec2da894b0d7624c45c78b1b1726427a498c5b306de07845888b210c561aec2da83b7071e28ec4a583c3137247fc4998aab12623b524dcc9b917262b5a590ca3b12962d3c8ff8aee962b28ec2da83b7129618ac35d85b3070e2d3c57783c115fa2c540f091ff16352c56311862b0d761acc590832b29da0aea588c5b515e70ee451d4a0f961e3dec1d847bf8d162cc22daca3b141e16d457987bf19fa40747d3901e8f7f407467e8f4f0b6a099c3df894b162a320c5968c5706a2011c19c90b316212c5680e8cfd1e9e16d413387bf12961aec35994ef0102320c62b8351162a0ce4588832f2167304c5c9917aa03f16bc2fe94fc9e9f16bc2d9821503ed2e4e5c9805b0c4618ac1f08f4f1725407657987469f4f0b841d84e9989c2531a67ec94b15e61d1c4da4b938d7654125c7d3fd12dd2e3631586231f4e1aec2d785b30b6239a419382bd05760fb406b819f033242ca5b8c7470c46187434994fc9687526c5444b0f808e16cc2d880a5022e00e257ac6330c722e3a56fcadf161e252c2d981e123fe2bd2507c7bf141d2bce5798b2b86a22a92579c5b516560e9c4a586230c3a31cc5798b8d1d322d0c63f86930d22099c67e91b7169e0dd45c94b4395e63a641d38aeb07d6252c31186290c5640745e482bd0d1a53bc63c846909da31dc2668b4306ea2dc280ec2a913693a661d383eb06de252c311862b0b66525c63f948115d61a2c80e4b8d92963a645c68c7e9d3316bc2fe4af3874e0dbc577837515e52cae1b7894b0b6607845958c311d32289a80ed4af298d3cee0cf81209d330dbc80f4b31a9564d6a595c349144d2bae2d785b3043207da2dac7bf12963cec6388c890b6a1acc1b7894b0d762c54a23832a8b6b252c63885b50692252c57586bb0c560e3463891d50c4618a430e896f1e4d2bae35d862b071a31c48ea85af0d664ff4195832d1daa39a480e45b5a6ba16d4601894b18e247542d785b307da06040ca819f183a48d4a61809b10d203a462380cf0ee61e9c5758b2b16622c6c86b86c718664ec48544aeb8d7616cc35993fd06560cb485394a68b6b4d744a58c710c561aec30e85af0b661acc19c8c4703ee39a410c8e99065630cc6488aeb16562cc458d85b527614d764a5834918e1475602c805b23a93cee79d93c106de4d729e0d3c1154d4da65ff8c110b82302279dc90d0d7653ec3df862b26d20e3479d870528f13cee35d862b0f7e53ec9b4838d0d66252c1958f3b16a60dbca23d4ed24694da69b494e31e77511c1b78f3aa9c7252c35d93fd0c56538c57e83871daa0fc2a71c94b0d764ff4359832d022e3b6405285af065639a4311862b057a53b41b78aa6a6d3252c35d93fd0d660cb408b8ed9014a257c2d7832b1cd20724311862b0742283c54989fb057a18e482e82c515422e343279369268540768bd91d48f7f16bc2d9828503f61efc1f5901d18911efe2d7901d0f7d47fe1a481cd18611efe2d785b3050a07ec4a58c4506921aec31591ff071a0e4454d8a93144e196c1d283a713f62a9c42794e50f7d47fe2d785b3050a07ec4a591ff188a31241bc8403188d47fe2d7901ca3ab300c19c8c469307022c213494ba16e0d7c4c1894b0b62109c85ed191074e2a94856ca3b06ea293a812c9a119512e0e2648eac929742b4311861d129654043a38690929716c44c18b8308da109c4a5804b215a) (ReplayFast.packedGroup 6 0x49c084800f021a00e460f809f175e02d412394811d3a329434a8c4b057a19dc1468a08832700640918adf18be013c63a8155007e16cc19991eb03c2312c652824723b903c60378c9f01ee0b9c3bf80cb00b2006463a8155007e16cc0c98c5f085e30d4024924f183e04340938309061a0ccc8f581e11916312c652824704e61d845d789a901e110be173877f0326317c0378c9f01ee032c02c801918ea055401f830f04b6049c60f800b002a493c3ac80450f4a2ebc12681ce8327016400c8c7502aa048c56f8c35061e096c0938c1f0212064c92742e780de327c3d482e701f303e407687af18be2f3c62582a5842a0a9477242e7807e01bc64f80cb003231d40aa8f0f00a6312c00c8c7505ce0ccc61a830f11750b9e09186bb0b5e1acc734832e8197113422e845115de3282037c01902461aec359806f065e2b7c62f840718e901be00c8c75241201bc60f810d003231d40aa80cb024e1dfc3d4812315be30d42178bcf01360b9a217c5af0b660ff46538c970d1e21a415482e91896091c85442e780de307c086801918ea055406581270ef23d8407492fd030a0a1406884c9194e1a3c88b40f1812a03c405a40cb80de307c00c8c7501960554091803f0d6e1aec2d785b30b621acc187830d186a322c0248adf03be47ac7cf81e1066609cc62f808d194a091c6258baf01e2014c91b87690eba0c1c57b8c9d085e3eca0f5c25113c501be03780e9164101be00c8c7502aa00fc2d785b308060ff42038ca71916325c62f868f04ce507c4348c35175e312c18781bb03d60a14174824700de51d2065c5af03fa08441068ca518be1a342398600803300644d480cb1622317c07a89b902a60b9c3d2877b07fe101464b8c8b06f21efc96f8fbb048e0dbc61a83af0612219c00a81268f7f0b9c5888c5f080a322c1ff8c9706f203d40a980190ef626a4315861d175e1efc05a90fd001e0c24507827d07592c9e10783069373040c07f89b896230b9c00c877b0b662c445d78045013e429ca0f8c3519160c440a981270212042c76c8059180d064e03e8193027d2c4607780cb05ce00644d48b11016a024c590d30f179d2c6e1548fe09623032c1238221020a0bbc3478ca685cf307c08680190ef6054c9608126819700643d28123007e1aec2d985b10ba2312c02987af05ce317c100815307fe325c5888285051a2f3c02b8b1b0196011407d809d00723cec06d40cb9636174462582e718be080402980cb007e2ebc3df944e96370b9c62f85d1189600fc02980190f4a1ebc100815307fe325c588828d179e015c142877b0b6616c47f080a500f600e4084914c9623327c59080cb0eba1dcc314861d0eb6101412387bf194e322c5d784e1179e4bf460f934f06f212f438a83b0955f126c05c49b9975e2f3c3df896f812602d23dfc5b3048e093486a8c3485cf1efc5e782e7175e024c00c87a50ba2312c3d780530196327c4d4803f02a625bc61a92cf03fe1d743ce8773155e06344dc8c96955f034427881b6937306045578185180e3f6c60f42e78f7e2f3c11080190f4a174462587af00a6032c01f85b3214e040461a81ff137209b4a0f82e7183e0a1404d8153030a1d743b980ce937316cc8538c350442174462580190f4a1dec09186bb0d66322c1988311248a091c8d9809f183e0434093814b10b2301a404c10d13711efe00c87a50ba2312c3d7877b00ae202461a81530f7e011404e8ed902122ab46458ab78622049a3dfc03f0ba2312c00c87a50f5e202461a81ff0196014c0a989a9175e1efc123944f24a653a42b98ca28f7f30d40ff80fd04420b9c8508285192e1efc19d8b1b180d202602b8221003226a42d98049085a07748538309048e2ebc87e92370296307c9278c068f5f327c2d980f901da03cc62f8bcf175e2ab48538ab7191630d412392448197113459340198ba200fc6258053169e301c0a58b1116a21d6400c80f7193d006600c8c4b169e301c0a58b11007e014c5a8875902162d4c14280e50f0e2024238846508e6328464e8ca524f614f42e08181019610eca4f8bce8033312c5a78c0702962c4401f805316a21d6407b8c9f169e2d446038c4b0f5e20245a9847108ca11cc6508c9d194a14f48a285c1003210e25a9cc4b169e301c0a58b11007e014c3c38b510eb2042c35b86bb0b5e1acc5b88ca1240a3ed464e910916a649ea5b8cc4b169e301c0a58b11007e014c3c38b510eb205a45b885370add2dc6085814b10e204ec5a9c33b192e2abc07a8c5e96a316bc2d8844d164e5264652845523f63272593c5af164d2d3e5a78b1b18bd2d3e07a8c4b0402312c029803f0b5e054c3ac844d15ee4a4c6524b31810a0d92596c54b02892c9e9498f7c964316bc33a86770bfa329258dc16124292c5607b81b6962308041028c5f15ae3292557c189179e03f41548fe10306307a3b0c053040a1d6219acbed1e9e312c35d85af0d660d1c0f58adf03d230d4197830f143d07ae0ac8aaf066a2c5410180530b661efca7690a7048e2ebc01e87590e9e26a43b081eb002202d23dfc053186a48bc0dd8fd2866b2c543df80470406014c314862b0b660ce419a8c07192e016408a917b1db206040cf8195015e2f3c60f90a702b22c44931922f20752c562d7844d194e2aac6528f7d08aa04143478e8119392c4607480ef179e2ebc0cf82a9013a)) (q (ReplayFast.packedGroup 6 0x18741fb86290986109c231846f089a0234045881923da16bc29b88a1198632bc5a98c072692295c0c084330f41228630e862909862284108820b1146329c63e8ceb8936074e0e98a5a994f16bc2d9921903ee30b2451cba324322ea2450c537114616cc450803d179e2dfe90c81df064e2ea42018baa9147446490748a182b603dc3148759135215e403788a1195a2ec49688bd0914314dc29e907f173e303c9688bbe85cf00542d8861d07ee18a4261842708c611bc226808b00f220648f6804b19662ecc65b8ca902b600f4077805505ce228c14e85370a7a2284605907f1f59228e108820b18f2486461c48a18a6e14f460581a126910b9e08b811505ce308a1fbc6b307ee14c2444c18516fd0fde1fb8015088a3c7c200895f2436123c44445eb809a228c2f085eb114201c2451c04d0b5e26b445185f300e12226143805d00b616bc47788eb11ba42e48128b530bc2177c4444ca58b5e309460a8bfb0082082c028829d0a6e14f47478c20851f01641474ca388ba13ec7a98564994331dc2038c60993f47d463c43f7802a11bc1fb8629192e473264ec185258d325e03b948485cf0b9c6054c8b979e2ee45da8bb71746056c2d0820b053931d60c18ae298e303d40778ba698bf31c462f8759135202dc5da85a1176d27064e08cab08c232ba638c15b029a303262fcf0f0eb21e7c4d481b7016e2e7c0c18ba0989b2f3c9078bd917aa2f5c5e18b9b177e2f44230815b0b42082c0778c4b8a7a0a7261ac18103123f6c6084c1f80aa014c6264c07996e126c5dc4bed82b6056463d4bcf808200f45d14bc783fa3b946164baf830a4e8c97e4b9981ee492a5c7c5af0b661d64616891110d248d25c6cbbd17de2fc45bfc4cd0f412dc601f804117c12d9e0d280da96a732fc92c8cae96a316bc5b28b670bda2d7a5a7c68f0e992cfe608845518112cf6517800514812b8e0888ae2955716bc5554b21896e4a82588c2251d3d2c3e19391ea95ef136c7564aef861a2a1256cc69123c1211e318884695af288c561ca11000a284a560c8cb11fa00144614a0f829643b2504c4d91d5911de2d78ead088a268c23b47bf94ce1efc53249b982965112433c5af10cd0576229815c90cf1a3475e48198b621acc3eec42708da14c23dfc5e114d51dbe31c86c71dd91d6e07680c90b5e3ab474784c909f6154c40c83fb0edd181666394a91975124602586bb0b5e01747478fad0a4e154c09044778c5218742d88463084e136426144699ca221c2222c5b108d652f2217c5b1013e12dc81892b28803016408d842e87ef16c4359846f29bd0cd687780b485cf14f47ae42878d6e016402e855880331a3c8944015850e2a1400a8bed0032124464f4019850e2a146538335070e16bc1738ca10b42328c54b8a8f1e46225c3a8901500322a8a173c287002a2fb43d7858f0a96301c1fb89dc850f0cd400a8bed05ce163c20084450b0a0a1a222c6b30a591006023862902ce15bc03c851f19d615e2173c445193a00545f6860500ae2c3c78f851f088a3274302801517da0cd435b82e709be03fc2cf80dd0ab200b482542e79942111464e860500ae00545f686230c3a10041738ca508ee1a5437980fd285231d2173cca7088a32743028057002a2fb458783350e8e3c7c19a82e7070d111622291df08d211946508ca5193e16946904605979e03a419a8387002a2fb431186290d6610a43ad84c90b1613b49a48c07031205343028c1f0ae614b43d7c1671c6d1816088809b251218143b88005274d1d6e2148335002a2fb42cf875b193e1ebc8bd8c068f5f0cd41c38ca70d6e16bc09881890ab2156c4eb89d90bc2519c652868913b51d6e2668a63002a2fb4248c5a50b46328428f8ca2880316bc2fe91c119490cd619a8ca687ef00545f681830312307c0378bce866b16342d7801517da16549a48c070e72325c0c589d90b1a16542c88739192e00545f69349180e062c4e985af0b62112c64e8335002a2fb49a48c070a7a10cc6508ac102ce15bc2f0847519490cd656c8ac708662b0a186c5af16fd0b9e65385b306de520461a85dd0b5e490c38a8c5f1916092c4f8840107ee432a147c1151db10a1e3a38ca683a716bc91041938b46294a00cc36f0e2a322c00a8bed0c561aec47e89f7072a00645259503175d03e61b5833b145103c634485fc819712cc98d406f80ae2c3a00cc251049e30d4a768c5e802b005400c8c75024608341048c5f15be30d200ac06f193e006463a8155002a301c08580f1175e064c093877f01961ea407c4193803231d42d98309061e0c3461a8c8b04e60782078c015180e042c028806f193e006463a8155024600fc5cc86230c3a16cc07980cb024e0c24187830d186a2b7c19991eb03c2317c6258ca51efa1a54123836f067219dc7318b3d0eb62cfc248828f050e16a2065c10b00a2327c00c8c7502aa00fc2d785b10ef21dfc3c28f0f089a3df42288c9d088e14dc09d833915d6312a00ac06f193e006463a8155024600fc35d85af0d66016406582e70fbe1dfc07b80f1179e013c3ac87a5032630d4197830f04b6049c60f8109002a073c0e9842f175e093462f8a1f066a0d6c56b87dc885f16cc2d880452861064e0378c9f01ee00fc065801918ea05540788bcf009e1d644d482e70efe016409186230c5618742d985b100922b7c62f81930612) (ReplayFast.packedGroup 6 0x15a42f580070a4e2fbc01f90f900e23084027920f249e2f42003c7f7060e001c21b85e1134916e629b815b002a268c65480550a7a302c0b0907f1846178c2938bf0892300544d1847781ca2e64913809d256510ee0ad8565104e201c23b80f701ea2e646548c6308760a944d044778aca20b4651926f19510fde00a806f134616bc2d88ead08c63a3c26484270a6e123c25b83f7244e11da1fbc06f002a16c42318427096e149c4d185a523c60fdc5d9447782b615946518821176600f4471807085cf056c00a806f134616bc2d88cb7242603dc1738ead08c63a3c26484270a6e123c65142e782b6005403789a324260b9c5dc8cb701ee3c4c6578055007a1d743ce81b703021d643bd80d70a4e0a745fb853716a645340b0810902810b9e6578055002a01bc4d18cb701ee484c0ad8f130a4e2fdc01f849081af005403789a31e2616c45f6847705ce035c65f8cb71772484c07b8527096e2fdc213803f08c632bc02a8491853a1d645a9877b080243e461440d7802a01bc23b82e717da268c78985b10a4e035c63d8c7917522f9c2d280f7096e00fc213846318ee015414e87590a7a1dec60090f90802306a06bc01500de268c29380d708ee0b9c5f68f130b72013c24885c50b4a2ecc5908bd28b7301bc00a8527134619646598bf3176a03dc21785b90eb249343bd90f88cb301bc00a852713461bcc54285a523c62ecc25b842f254249345cc85e3821a44da06bc6230c3a16bc01f8b7117e62b7c379869501ad124600a806f08ee0b9c02784910b8b2ed45908bd48b7301bc00a875900e21dec410930917e62ed487c842f184911de315861d0b5e16cc0fe8477041e0844105820518b230c462281dd04ce480223bc1fd0b5e16cc63f820303ee3152173c2e701de00f45f6801500de268c78985af0b6616e465f8c7f0a4e11dc5fb83fd23720d5c64d812910d21dfc9e28c548b730b9c91244918de62a1223bc8fb1ead0b9e5f6801500de268c78985af24260b9c8f1847718f608442488cab1d1e154c89c8c0c89230844077803d0b66015418387590ed21dec8a681292606003c1848c3b25a602d223bc01500de268c90982e723c62fb478985a518f20844058c57301610fde00a85af1d1e154c89c8c0a8163005403789a301de02c42d7924d07ee32a475684e709210fde0868055226d0b9e00a852700dd035e4dd85b5136101be00a82e708d60fdc03780d7290a00542358867174e08940f3c4071751035e1fb82e7002a11ac037886718e22bac23b85af007a17f42ee815b002a11ac2d884270c3a16bc35986890a061c6c7568c1f01ae28c453f8a63150e2a0437286590c721b1c2dc88451072171444185c303ce114c14e40d78b423312037c4770b620054173846b084e0fdc2d785b300de021408280ff180e07dc49187ac80df11dc0ad85b1002a0b9c2358427091e1acc29883f70b5e16cc2f18c71182a07dc0fe88f311da035c9028e8f1382483c5bf806f14ad035e1fb82e70b620054235842708ee1acc60a88f30b5e39a45e785b303ee07f404481fb0bc631c40ad848f0a62012c08a828f027e024406b80b70bbe228260ac5e308ee0fdc479892398860fdc638847702b616c400a82e708d6109c24786b30a62012c2d785b3007a30549028e8f1382307c3ac8e631352091c05b92cf012202544918ed90256045c0f08c18924716cc03b805703ba31322f1c47707ee16bc7a7892300b2017414388ef11d623749b48b530a7a178c62f8bb092473d3c23b801505ce11ac2d8842707ee012c49188f318bf3d3c23b815b0b620054173846b084e123c359853107ee16bc01e80ef182a481474789c1183e1d6473189a9048e02dc96794ed012a31340378c27185216846524c1581de00f40ad8015009604540af828f027e02440c080b713521e6c0db85a11986314c230876091db31a44768c66980f16bc082850b18d2319c2d090fa914322847b449238b6607f4616892303bd2dfe01e8e630eba091c12687691d3a4abc60a48f397722edc476c5a1244923a62d7850321f5177e2d8846b084e16bc02a804f11d223b45e88bd90bbe3ab428188f294af00f43ae8e630ed2091c12692cf1d3a2f0a504c20f040e083461f921918fd228600a85af141227023d6c62b0c460b1415e8bb717362e942d0828d140511de173801508d611dc4338c65002a101ca708c7a88ef1acc00a82e708d614c42d88427091e0fdc5da80ef14ae26a423b803d197e1eb44e090b918a222843b04a57816e4b3c04a8bd500de3092450cbb50c5618742d791c917da0c8490c8281191e30ec12889f28f5b0b9c1fb8bb508ee270465f8cab00aa03bc01e85b1002a11ac213848f0d6614c4025805b11422f5407f806f054a30946328095041e02dc62f876900c61eb449148a181de00f42d785b3259e1da40fb87ad83fa085c5f6830688ef11dc00a42e787ee0054314861d0b62130c213846f05ce1eb465f8cbd19d62ed23d6c2e7002a16c430e83f70c52130c213846308de1134046881923da056c4508565105220b44d487ad101a301c40680f714ae2dfc01e849b195a01547878211041631f490c8c3c96ff16cc5d8805516fe322a52bc5af14ae29542ef8500980f03dc00a85b10c3a18a4261842708de11342d78cc31772301c52b8a550172160476985009143056c17380150b62))) (q (q (ReplayFast.packedGroup 6 0x123c236804b0d76015c04e82a5272a3b645f18be70242014c0ff815929722fbc228938880df005ca0f8015000e148c02586bb00de015c04e8ed90212048475480d782c60604596406f802e507c08085b3214e0054222800708da012c0378f4901ae0c341888bfb0b66429c00a80070a460404025846d1e92005ca0f8a05088a308c35d86b3065e188c31485af02c652e404784ed0446085460b8c21185213345914311821a0614754430d82a60054003846d17922f045e98bc3177e0824a5c8bd100aa11442f140d78262035a037c15300b20174186806f01af042c75483fb29a501be00a80070a36148c40c848f18122efc5fd84511111005e08085b3214e0054222800708da148c02586230c521aec3598331002e01bc9ca8f491732016402d805d09da035c18683f718122efc5fe8c03099a0c444aa43f7802a001c28d85231032123c08590ff1d521dfc3c181890f521fac5eb8bc3178a2f2c92283e987421602186cb9917a6302c0c4913481af18a4311805d09da016c02680591732054c00a80070a461acc35d83310a3616bca5d80d7187232345e98c0b0622062487689630866255206bc015000e146c2d18451187a303c62981ff137101be00b8153002a001c29185b3214e2dc428d923302521dfc03781b501ae168c61e8c7d0412477c656805508a23c3a06bc01702a616cc8538015000e148c919812900de06d43bf8b71088a11b463c8c39041232ec8ef8aab1e9e307c6548cb701631154787406f802a111403780f7016101be00a8007002e054c2d990a70a4648cc094877b0efa111423685af122221a4058806f0bba533475e40b198f2100c646406f80de0054003852316e2146c40c848f08be1d845c79143241501be91d8c7e802f00540038523020211b40258be9002e01647a49254802f0054003852317d22f7492a814d002a001c291844517e2146c5fa85a302022064247846d00964e547a48bbd00ba06245f784511719001e00a806f0b62001c2378583084d001e06b8007002e32fc10285d118a1005e00380d7061a005a035c5b31886429c6164017800e005c10280b101ae005403789a307d2313c2d2806a87d3174406b431f8c5618742d98c2f29b210b2035c31f00d6019c0fe85b317c6310c5d28c2d17fe10b40ee8309048e43f4870879b182e06dc0c4818b178a10bc624431f80d6019c0fe85b30ba22f8c5d28c2d085a07741848247188643f43cd81b70ba230b41338c4707f231240c081fd0c561aec2d785b310d221647ed8c2d063e0e3460b83e9030a0aa45e240178162001c035806703fa035c00a806f134618ac30e85b324262fdc00b842d03ba0c2418f824719220fdc5dc827f21fa1e6c0db83f9193642d460894db03122f64217c0fd16350fde06b8007061b005c2d990a70ba2310a058c00701ae486400bc5d11859001e00a806f0a4e001c5f9924101ae02c421b801500de268c65980f71e26178c6128017085e2ed200bc007002a01bc4d18f1324822fcc65980f701ae02c421b803f0eb21dec65f8cab060e1e7400b9139229a06dc606810905cf06047ec40b1802e005403789a3000e32cc07b80d7068e3c4c2d785b11d5a118c26484270a4e123c25b924109f610ec40e88e30eb9005e003801500de268c78985af01622ed400b8e8f0aa6149c606913923c5005e06b8347016210ec0038bb5002a01bc4d18cb301ee3c4c21b8cab002e123c00a806f1346149c92091e30eb226a405b800f226d005e00a806f134632cc07b85b1084e149c045924123c61d6403891390bc626a43fe9137181a4934007801720fe02dc29b84f1255902c600a806f1346001c65980f701ae3c4c2d88527096e49048f18427010e118c21b85e321ea4932003c01500de268c23b80070b4a035c00a806f13463c4c1fb843702b616c4173803f0eb201c43bd87fd0162109c04385b90bc6493418690f517650c36654914d227204a400b8c0b061210e489f90248163005403789a30b4a056c25b80b117650b9e003801500de268c29391e282834b543ac400781ae005403789a31e260fdc1738007091e0c340a084fe8a7706048cd44ff886e056c1a3843b1a423d5a0a0c06f002a268c78980d707ee16c4003848f0a4e0c342de84270116021c21b82e702b60d1c3118629085e4a8406084ed005a024427f803f0bc61d7414e8c2117821dcc29b853d25162fec0c0814089ff056c5f78bdf177a133464e87730eee20ac3ae880f0aca15a4020899709fe14ec37891628b7b10dc0ad8015134616e45f8803f05390c3600a89a317324a849134007802a01bc4d1847700de00544d18f1301ae0b9c1fb8007086e056c1a385bd0b8a10ec186875900e226a440792af0bd6149c5f745eb9346149c2648bf117be14042668677177a2f942f3c0fd26190c3621b815b068e10ec038880f104220c418645c5802a268c29384b717e22fbc26692a1177916f6037801513463c4c06b82e707ee001c21b815b007e1d6403889a90ef6203c410883109220c3425b829d1eae16e428086750bca2d42186c15b002a268c2bd85af17662ec428084cd0cea19dc5cd8ba701fa088417782a505da1594186824706de2e9414284330bce17dc2de8b808923528405b443b807e010401e88a3173910de2e88c1e800f056c00a89a3009610ec24885b909f62074407877d1056) (ReplayFast.packedGroup 6 0x54c01f848f00aa10a43ac845508020fdc03787690efa43fc21b80f11852446c59f44379826446c615406f802a001c28d85231032123c21d861d0c52130c20083f7002e16cc9679253048e01bc0789481295903c62d780f0880316bc5dd80f1177101b6036843b002e0054003851b08da111427f94b9080252ec21b805521f21dfc2c085a30afe318a2c0c015000e10ec22284ff080210dc87c877f06221dc428d806d08da52e4a5d805502c601640a9803f009632d42288c9d1e1e2f5c0fe94b089ff0054222806d0876054c01f8017000e146c27f877f0b0232d46338c0f00a2477ca5d84511e1e083c1068cc329c231f22c0c015088a13fc3bf806d002e001c28d85a318c6302c02891df297615fe2bf843b02a600fc00a94e1196e17ac05844ff80da10ec27f85a321fe302a27fc43b002a001c28d90ff181d0c4600a800708761dec87c806d0a36148c40c848f092243fc1888445086e100460585a3181d10de0368015000e146c61185a3184d0c460038ba122362e7a036c43b02a600fc00b8015000e146c2918819091e13fc2228c7100da0c4421b879b0f3a12445d38b27176110de00a80070a46146c27f8445002e31c421d81531032123c0db8181086e1dec248812521fe16040848fd9173d10de21d8153002a13fc222801718e20c4403685dd007e16bc2dc85d1188610dc3ac8a850be217a45bc431180da13fc00a80070a36148c40c85af062116e600a84ff088a1604003801700da31c421d8153007e146c29188190b5e2bbc54285031d5a16e462c8c77041e015422a87588b7310ec00b8015000e146c2918819091e0844203835718c211548a04581802e079e0f38ba680db13fc00b85af00da160407889b48b0301b400b91b880db005400385230a3613fc222801718e210ec0a98819091e52645dc83f7185212443cd81b7186a01b2248c9a90ef6124227fc61d09fe15a400a80070a36148c40c8629098616042f585bd0b72015422885c48bd7005c2efc5af0b6607f40fb8c428b8b10ec0a985e3137230a42008c108b7b188c30e801709fe1a548e045b9800e477c65745818c46187400b84ff0d2a47ba27fc01529c216bc2fe85690876054c01f8015000e11b42d78675264e180c04481fd043213fc7568c1f0b021df43ae85b908a231e49818c388b7310ec61b930318ed16062b48017002a001c28d85231032123c40e85810a0211446504581802e327a2bfc40718f115a600b80f701ea318a27fc015000e11b423bc58b0add10ee00391df002a001c2918bef0876005c5f2861d0c46101c5f394e10d2a47045fb443b802e0054003852317ca10ec5fb9499080e2f9a21dc015000e148c2228b9d007a146c02a801717ca03d440c848f0c4618ac2d7820f08aa11dc5f385d108762f8c07f85c1057a2ef4967828d0ed21d94583875d1ec206aca164477802e00540038523240d10ee00b8015000e148c5f28445173a11b4025862b0c3a16bc0b48e9317c6170421d8bbd00ae3d2c742821d17c209344f9443b802a001c291846d02d2012c7498be30b822e7428d801717ca206424786230c5616bc06492cf051a0af43b489430f62023c8a2821d03762f82188c8e91d590c3600380150b5e0c3457b930f18410c368ef8bd080df30a4036d30f17b1005e00a80070c3a146c29188190c52005c261806f261e0054003846d0c3a146c29188190c52005c261886700de0a949ca8adf185a16bc57b8c1f00da0414186868f09be1452186c153002a001c236861d0a36148c40c8629002e130c4338cc7177630ac65880ef061901be0368017002a001c28d85231032123c8ef831100de2e6c5e083f781de43e484692ae80df005430e80070a36148c40c8629002e130c23688670bbe01b40a98105091e012c074806f00b2058c7d6808f021207f409291370efe1dac9678bb908aa2ec2188c06d002a001c236861d0a36148c40c8629002e130c43381050096477c88d806f17362f645e88bbf08aa44e4108820517924aa45e2406f80da0054003846d0c3a146c29188190c52005c2618867020a123c074806f06224b3c878876909921df428a90ff0d1e304a188d20f17722ec45cf8455137208147a78ba480df03a40a9803f002a001c236861d0a36148c40c8629002e130c433848f0b5e16cc0c4818d173e2cfc6088c05259e21a44d4876117fd01b630e8015000e146c29188190c52005c2618105091e11b45ce8bf90d1e145426484df177a43c40c4818517ba446c5ef4017802a001c28d8523088a01b400b8bf50b462fc200bc06d002e507c00a8445000e146c03783110b462f5c61390f923be1de4a5d8f6119390c4600a844500de2e640a9806d002e507c2d990a7000e146c2368c3917a6308c0278cbb23be2aaca5d8cb704160c3622a85e280df054c0368017283e040400a8445000e146c236852300961aec02b809d054a3b64084812102c652e40478c1f297607f4111806f226e114422a8cb680df06d4036c017283e005422280070a36148c40c848f00da03dc65a8bf1184643e43c187eb0afd01b600b941f002a1114003851b0a462064247806f17e22f7c1868bbd030a0c443bb8f61101e1e640db806d09f61d6c2668bee8623061400a80070a4616bc64e90c317062fba186c5b3214e0054003852300de2f842228bf1002e507c5b8851b1032)) (q (ReplayFast.packedGroup 6 0x383c24c8e2288ef0bf49a9444180fa011c025808108821b4423b8532888300842c0857b0de2238447388f90d86240400e86d52072171444586b10a3a20cc2208edd0dee25dc1a589568de3239c47c801d0daa23842f586c30e1e1bc43798eea8e1f007436885c5137e48ac4c046f38de21bcc81c892f0852457c4b646f3911a205c7ba891920da2532378c9bf125225840e685aa8bd71bc401085eb125d1bc636180470096226444b88330ea21bd480a855b0af614ba220c07d003e11042cc8ff48d173904727915c8bd7226c44c8f7510661b0c023804b20da1bd42ad85330da21b344b645e993363e1448f45c58daa011c02586c12072222c41994b70de916e61e283510811111600e87250b8a1d1c2e2804900fa012c03f85e90bd611144db898106ca3612222c01d0bd217ac36086d50bba19643788f850b721114493899907421a2a378c07b008a012c04085150b0612fa2dcc049009653dc33485b88d1719748b846598b0616022f5c5dd00fa011c022804b010226cc32c93d70b6a26f4838856f0bd5196603d8045009602042c1848124da12fa2f4c07f010217a433485b9290a331a2f5c5830a5d17a6040807d00f6011c022804b0b0614bc25f856f0b1614522e8c047009614d22e2c04700961b342c485348b73160ca128e868b0301f4023804b010211dc297401d803a2422010c04700961b342c28534803b00742ca88a6803b0074368804700961604299401d917e060401085b911f215ec00e894f0b7a16144b645bd85f20f0c1cb86c120be3db43ea9472803b060401085b911f216f400f807d027e01fc1b3857b0d8a16140c08045003e00740bf83af0362231c48083930e1e354466c90e11ae516f62de8969069225fa2dec35106ae25322dcc047009614bc2c0c07d010245b22b4c39720c50086338807d00f6011c00e804b00fe020411f83e30ad214bc2c08ee70ade165c2a380dd1e4214d415f86cd0e9a1a2c2ea80208b03011c025857f8d6214d22b4c07d008e012c040858d0ae615bc84586b50a6513fe0d888e088c716540bf44458c7218fc493443b8b2a037221bc975133a0d2c4a94429930225b41a589c2866b024c07383352859100602d80570c5a1894161436b88c6416a186c171060a4d4210acfd521e6096a0f7c5250d7901965258a4500ca1b34526406581be019452740f984c2404206fca430b2a01a60d889cc80cb019452485ed07e901963688a13073e1b541ab86bf0d623f7c7c98a4711161f5c41986f70bba374c0f28f831451005e03480e5000e03bc074801700ca489c5cd806f054a2ee45d28429176210342e080df173e4c3c5d08111030603e40f78439225e485a0f7c4291762001c20b86290a7a2ed426f84710a3e49b207cc06501de037c5cf8069244e03a45cd8017054a2e940378bb908522ec42e0930f1742060c07c8007081a015c07286bb0b5e1acc5ce81ef0a7a2ed42388f4915be2ea41978ba3061e0ce458941efa57221c206fc0ef00ca005c913806f177203a45cd82a5174a10a45d885c101f2015c92780de81f3001c2d7804903de26aa06fc06501de005c0748b9b054a2e94913806f177210a45d885c10c561aec2d78ba101f22eac1c68a4706d6037a0f7c5b7174503e603280ef002e03a45cd82a5174a489c0378bb908522ec42e080070b5e099c5d185b701f2067c0d68ad081f32e842d78bad030e068456840df975a0aa498a4065802e03dc07281ef17322ab402b809d054a3234627806501f2037c18683f9193103e62d990a71872257c5f89245048e4c1206fc0f703de302c00b8b99054a313c5568c8d01ca18ac35d8c23071a037c07c8c9881bf027410a406581ee07bc2d98017214e30e45cc82a5189e06ec02b8045013a3b640848aad00ca039431586bb0f461ea43bf84371816100464c82a91fc2036c06f859d071a434221bcc8d008a0a3c55b8bf08803019403380e5067644f210ac2a916cd07be00b8f4f01d210040f7831117a2001c00b806f17b216cc8538bc30b6e2f142e08215044216cc85386bb0d662f6c347884d217508565ea8bd90b5e2f243798b8883df03a4200831117a2001c00b806f17b216cc8538bc30b6e011407285af08e207bc5df8f4f178a17044d68f4917920ce459d41ef88e2001c074840106222f44206801700de2f642d990a7178616dc022806901ca01640b18f49011e2f2410a8bc50b8207bc401841e83df06ec03480670f6a1eac3fc81ef24e60d2c2fb431189b20c42214c4db06211006987809d0c5248c42bc43118b5e16c4972430d833e0aa406d406f88e6219a036c7b3026d005e07a80f7126631c4631809d002e48c4633401798e224cc02b857b002b001c20b86290d66473429a4007802a005c0038c71088a15a2003c015000e148c28d806d0c3a206431484c30876054c00b848f0b660c3421481fd06220fdc18f806f0ed21df409490ff061210dc0ef80f1185a17448e5431f83fa083c108820b063e3162188c61d002a001c28d8523103218a42618017174e083c200430d80da10ec00a80070a36148c40c848f061a0fdc8ef8bb0861b005400385230a3601b418887870c3a206431484c30876123c2d7830d09fe042c87f81890efe485c3b58537259e3a3c5d844ff800e477c604911b184110a600a80070a46146c03683110c3a206431484c30876) (q (ReplayFast.packedGroup 6 0x34b23f0c6ed27551f360c48d688ab31ac42ac47b382b6056437c44eb803a0904975421583760852272c4eb09ca18ba197c6d1065d1eb60ad85a1036d04760b0813f028a155408e47ab800e2eb424c8c988f53210c43545fb8bf63aca053cfab01c2037428a850f014e19a497647a3803a49c20a0c03d02811e760c181388f0703a45d74777873e0e844f144358eea202c068801308691dbe206844f083d1d860b28fec8eb7115c02180f702b21d62396c03d01ce1d3a387c4db01b91bce1ab81288de3139c871467ba636030413880a08cb30bf48cf45c38db2194c21985e50b86204c267401988e200622fcc0ef255d17de31886d90abe460a2f8c6d90abe256a2f5c653106e205427990048bd320cc3eb86db06962b6c19e85dd2705171e148828d1b3116a66858d03051634622c0caa70afa2a222abc407208914ce07f910289ff116420d44778c9a08ec05e827c888f0294220c19b02fd06560ca8fda887b010484842cb82a204e2144c01d00b23dc212cc54d087a00d422340818c8a198c28485f90d2101fe021849908ae3faa00ec01d1212165427f88a680fb18b4260407b876e3cf2025cdad19ae09446c040498772396a023c6cb20ad0086719945c803b008400e8900808b0f54299401d803a011402488851c66011c49d8ef312e5011e2c180468093011c2bd901511cd01164708045111a40e400f89b2808b01ec04082590cea123c28b804511c213e438287250e8633940258e0b092601246c68cb90ca2011c2bd807d0c661c0400e88370c3219e433e85b7136624fc144855680fb13e4319801d1136225c41b87510cfa007c38682c507224e1449f82cb124d011e12c86750e0a1c9403e807b00fe0204023848f0a2e1d0c30386f106c6110454243638afa13e4710404786c6263c023804b0a5e156c12c89950daa264499f8581131911062f689a686c701ec04082590cea012c02284bf0cb2145212cc8f104b200744594259888222bc23b825912ba38fc4428e331de625e212cc07d00f601fc04093910452197c1b1870100fa01ec03f80811f2616a44468f7504b2124c72188b884b33e4c4428e331de622343dd8363045218f412c81cd129911de220801d08ee171c2f489128b8f11041b184770c7a197c2e38927131208a41cd85f08b8f11041b184770c7a1b1c2e3891b072e3e622e3c6c71f2a231a23bc01d1166239c1e4865f05fa4ff41a386d1008e012472a839106c618f4363876f296a400416486df1252467c4904441808e012422086d108ee0e9472a447788820d8c31e801d08ee171c49c89890cbe0f2436390010dc225c22e3c3630c7a00743f08533127e4cb449b447787224cea220c3630c7a11042e384770bd60e5c85f45eb8c8e17ac1c8923d04720e7c4a745eb88ee171c32f844106c618f480086d50dc225fa2e3c44106c618f400e89350d9224fc1cf8f931dda22144a08e331cba16bc2e38ec90cba24f48c38efd1271171e00e86d5128d110600e8f8e86c700741b185c70bd611042fb893b12a224741e489910c72007449d865f008a01248328985047209f41cf82c524fa25ca2fbc5831f2d17ae2e383631326259c496864d135e18e42fb85eb0daa2a722fbc01d128a0f6c4be45eb8d9200744a2865f20ca40044c58391047248f22e3c363003a171c49d8991123a0f24363863926760e441d290bf1309171e368804b008e160c29a4533845e50821b1c01d008e012429986d10b8e25144d786c71f2a262c72a82fd07224ff416483c906c5171e3688247003a011c02485eb1caa0bf41c893fd068e171c49d899105920f24a5a45eb848e17ac2e389848bd718fc1cd822b290e17aa2f8c3d5112517ae00e8045009624ec3f093d71126197449e45e9927e24e449b86c727b117461cd88928b8f012c5974533803a14cc49a895d0cbe0e841e494611f2514ce00e86c9074614cc49f900b039a222c3e790d3126d14ce32f8e3f110a38cca3244778d821b244b44445873e4002220c6450c8e247221bc85d1d8a50aa214c5c70bed0d8e1a394b486c30f1416b8e351df10c4e71a872c85ef194433d41438ca23b6a059c0511371007e3638f78803b1114466802111ce23e422085e10bba10a400f80b3003a11dc4bd8005148d02ce368807d008e012c04090710ade14ca00fc44111ce23e421488e100fa01ec03f8081120240e44428e3301663e1400f88b8816717b400e859320ea243a00fc8f911c2239c220801d0daa40e444587cf0bc21774361801f20e224a44bd81cd074600ee1a582f30625007e03f807d06c640e444588330d86007c0a1803b12320d84490403b8be617c401d834b117d00ee0e69039111620cc2be86c3008e011401d80490f9a334469b86f91a9a0bcc17b80b30296157c0288fc48853239c47c84410bda2384222807b0102143c21b84291f0a23c221bc8f911c2007436885d10af610dc81c88851c6645744ba8477000a261a21bc0470096267ca5b868a8853007403e804900fe17ac21b892f133e073427883630852360a21bc5ed003a40e4446888b110a3dd43e78e3322ba17a41d18e4312ea10dc1798b388bd7254c4b685c5a2ba3b1481c444191c2007447c86d511ce111437985eb0882457448f8021133e15f42e285ab0da207344a946f3803a1c9403d807f01023e1430385170e961bc6022804b19d2) (ReplayFast.packedGroup 6 0x16942d08dba8437086c110832e960311d42b74aff8b4636fa57bc2c5080a38ba572cd79030635a2571c4071bad25f633a8aff12fa2c0256fc4511c292ade3768e6895572aac2d185a51c492aae70f85a11c35295e0c292aa9483013c6794975849a25d209dc10b027528167fe8534922b014448a49fd85ae27c24e3cd6f031234ba4e1c14d02b634c24e0c5b30d76077419740b180aa02c24dfc2b30ed926f604891d08eb71dec3ad400d82a643e42f1877f001a200420d49bb8ade14dc4dcc871212a43fa4dbc4670a9a26d60b1856e9367010c7f549b18e721d1a4d7c61d0c5213024d6c0f30e9e1d747b08769255613c405b49ab9b2a08046d249a7a23a1dba4d2d0410071122636f848886a72a7427c84f716ad0cfe1a9833f02a21be24d1d0a314260e544f1499f9a92062467c499d830e06140c18cf0801f0a340074913939206c450d418f831e491a420c8411226339c24b8ce09227126424d8e0c9083382c672849d1c411fc668684cd1b6d1d5e104820d1b01002622b80088097012c66989128d6b1c943a545ad93960bc62c98a2c81bf0bf417880df149d0bc617e8a2914961ad4524835114861b6c1e782f1108222643eb8833067a07943ab855f1482291436185ad25c645445234757a0aa1b0c52246b585fa1d5c526858505fa1ad451e8a291496290c36d8757149a0f3c88889e70fe221f443a88371c66512c76581b1147e4f4452747f185fa28a44ce8a4a8d6b0bf45148a4b06a21d5c52683cf0d6a19242c391110e46279c1c882d708121fc4419899d905629124ccc35106c11d5e17e87571485265e21180388eaf0bf41e78a29132e293c42088970ea2226441987d7113620dc37086bb0d720bc44cc857d147a267452286390d8e3e4c80589e7133e27fc32f89a3134a198c743822720c222643eb889b0f861d5c19e49a5948e07a4201833c934729244d0c5a32795267e35d93eb22922ba45248a3f22b2291a4cec5dd14961b04971499b833a3c324ccd0151489265e17e80de879f0bf41e78a29132e0f141e9c595149d0f3e4cb859507720efc51d43cd879a0f4c1e789fc879b271c1e689ca932f265c1de83b91395265e17e89cd078628a24cac3191d150e6e1cd822b0c7e3afc1b645d18456174218dc6d10635264e115839b0fd1250e02b894293231174571498f8c52188c276498da5ea45f24c5c4af257e00c48e94989820611ac95842a782b63d7a135c1bd054e016c2378e9d04d6120c8b3480b85ea0e4c364880a930f1b448114985829a056c2a143d19456297c1e88a3c9303187438d49618b0a258475a497f80b60864047497d961213cc581497b89f213c453449799506294c2798a6287b70f6c4ff47d1808e1f44721497784a225d62db89f081b335c46bc86771af9017e06c805e92e7349c0738ce492e35204195496d8daa51324b4c2ff03b9259e36083970e150dc611783d506e1258e71889618c3e15e24aec6d1074e2ca24adc2f507260db2269c57d09a5255e107829c871314b4182c417000d05c6182817107110d2e1a586db0df1209e328822b05ae0efc1ca87290caa437c430938089a70f14370839705f2209c269888522a525561d0822b21b1254e045902a92a3087c112832e929f18d427c91e88c8319047634925924a14c2453c09502d91ede11a90da84c7040c131828381424b2a067c5a102b646fa036c111050500460918530801f08048908773019e003c008806c8e1b086c195469f88ca136c97846558456194416b87b726ad17363519482899711cc28b42978b9a39a2076c69f045e1bfc319865505a21c34446888511221f0c41b86191cba1d5414c829727964d849cc88a7081203b426582052739253602b80fb1621251e01e804105ae094a4a2c09f02fd128601e804308f218d427984a0891304d42448e6691f30f6c47c4191822206440b64441852222fa147c1170881007600e828e928700747a54941803a2e4a49fc01d259124f600e8ae4887f007421f493b803a50ba49cc01d1cbd24de00e9344926b007499e4933803a4be2498c01d1e9124be00e8e64925b00747934929803a3eca493c01d1f59248e00e8f3e92430074730491f803a3b7a242c01d0909120e00e8482923b007476c491b803a3a4a48cc01d1cf900e600e8038811f0074047491582a2312a47cc1e911f1244e66e824d1b0d243e33293c29213245400349018d8e3c6a47cc6e31d861b72383c2c12505183e307861328c21c1a479d25f0e3923c600e84711e7123b60c68f40892303bc248415d80aa0572474c49b0325239e02094748c6318c49c747c78d86462230bc6db0f8d13ae3238616815702ac27548e18c724cb2466c3c5126120c6361883080ff052c03f470f81fe1c3a463c3a1292509662338258917f03a497e40e781ce50b2459c6d1205122be368901886571b4419543318da20cc2196c6d10659229e1e990ae91471b448d348a18da23f8a449d2fb1ce122260cd941c8dcb1b9479a486b8d86462a2ddc6c50b7521a631b918090cf1b148344859880e4e92421c6c3266920c636a933090571b0c9a04827878a4d1a40ec4731ea920660219294824f18d49cd407f8216049a004c499260e1da405b8009002601fa40bc6d10665204e24c85f8901f0ff46e5480b8dbe4c7a3fec01d27c23c7a3fcc8e5036222aa3f5cd6d0312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c2ff873b0706441c5fd45ff8b2a2f3c16085911f6e15cc5da86750e0e446c12f855b1e7a437460686cd2106394c0f185ff17622f545b888e912262ebc4fe4c0d91da0dea58ec73b163919de4e38b3f0cee1f32605c2b31f912fee4208bfb139d0c0e181803898133b3496f4c07813e0df40bf4bfd97be2fee4bd87cc96e33cf45b8402b8056279c1d08a4c97eb070c0f942658c9a09943174be397c6371a5f9c0a11cd52fc61fe8da497df1ebc29184be979f3c345e743fb87f6535237dc64d0df6146c2604be9a6ca15fc39f4be59ade353c33b8d6897c7364c2e08db697c30aa475b4af795ee38bc2018da497bf277c4e7836313a9036606c818315ca1cb433b8d6e97bb04bc08c8b6897b7149418e4bd599ae33a433b8ce497a701e403a856e979f097c4b08bce97972f2c69d4bcf8cea1c1c12f855b0b2a1644819837b12f62b925e5cd450cee350a5e4c11121cd2ec67108dc50cee38a25c9c26d26cd2cd659a8cfb0312352a59dd46d1b8d0a661688298966b06140c18cf48c0319d41da83b1115e0bf42d7860095c72b8c6df472d967635c2300c60512a218022e3c5e31a7516a62e385a9166a36c237ec38b0761034e14880d28c9f193c28e851b135e1af2327cb811725097e2c8825e801f053c00740c3813e030a03ec62100f90afe2d193b884bf0afc12f82c1018e4b7c786443b8c9e194c53342bf88760afc39645b792fe0acc08342bf8dfa0afc3688bb1172a0c8419385952692147c33a87070e622ed486e831d241e47dc61685b697874e1c4e546fd976a4adc37e8bb5057e097c19446fd977a2f0c37e82be978711b42b78169176a0afc12f83290cea1d3423682bf1d360e9c389846d0a361b44398873508c645a42bc4b8f829a004a396cbb50cea1c1c12f85ff256e1cb2554c225256d0afe15f85250a3e059c74887311e3e2aca484cffd1fed0afe15f843b8cea50ec2c4864905825274882437b93be27544e889dd139e1b047a242bf8cea1d342c28baf0cea1ce43838bc30cea1d34366890905821cd4398825f075a1c4c29a910706f618bc15f80a908750afe12f83ad0e6219d43a686cd12121ce439a8535220e0c0c1bd8ffd0bfe2aa486e82bf1fe12aa612f83ad0cea1d3436689090bfe1cc439c870708da3ff4883856f1f820df40b18aa8934b187431484bc898b187431484c486530ca419649978eee27e41ce8a248973242429a84b908c5120e2418997172125a68d8817113490ca64b48328929718ac4a54b35852a364248ec6bb12392afe36c86db0dae2cd255ccab9171e13cc55f400f8672003a5e2c4710b22448a520c05114810bfe17f832e977f0ffc6e7471184de3e2a12fcbbf04be19d43884bc392f62e325dfc25f177b19d4a4747118e9a1c448c74bb5811a44aa1e6c3cd1399248e4998923075d0c7618e81ee976316bc3748e77063b0c7455945c78b8e16a25d7c16923ae15ba5d6c9cf09f22752396c97b0e5916de4bd85b696d33a449de83ae957b187431582808b6f32dc00b8bb318722af42db425f8cea097ca1f874c96b70984138862e925724ac5b4892b09e62d6a5ccc61d0c5609fa5afd2db01812b764ec89d713a627443e389dc95ab187c81b4a518c36504a13bc5ed0bca2d7a12fc6750e62097c292816704ee04bc752836f0e9909de888874c84bf0b0439a8b8104be09dc13280a10c5e120406047818cea2e6212fc7310e6a2e04a1d86cd22ee192c231911104be294423691070ade02243c08add0af12946366853484bf1cc439a8b8128761b348bb864b08c6097c3178f0d15a9118e88092fb08c525ee33a897912f613dc5284b99a3fa471a5cac46708912e4e88384be9567059c7e346fd8da214d237dc64d09851a7637d869d0df9038e05480e29563233455883bf156509d613a92cc95bb187c9d4497d85a225f24fec9fd15b90d4e1a98a849723105401c4b8d972637341fc8dc895bb37546c5830f1a8127f65838b8d13fa0b5c16885ed15b905560aa9136971b34e46d0830f1afd2e2e5c88b951715178e0a985e296cf077c3c08b6695532e345548e0107fe36f25c9c3fd08063772520c05514812e3e55c8aba971b4f544ce8ad08c0f11d430392ff01122e222ffc5ff17192aa69ea899d15512cb607a8b2c971b0b04794856e963b0e0c35e4ad5924a459c29a4279800e09e45d38c5b18d225dc6174ad1963a2b542f28ad09713119c7aa4b838a8e176a5c0c6b312112dfe91f859d24052c762f68ffe957b05340ac8d54923b048448e472d8e5a37242028da0955319d455c8abd163a2a142dd8aa8962703d45894b718ce23f42564c2a105d12b165428ac50db22a144358ac88027010c3ae8769093a4a6c0098fea96cf16cc35e4abd957a13e4564472d8806101c6d345b7800e32d424e8421808216dc22d842081a71cb47b080d296af125c5ad4b51847e0f8c1614b3f9a1a06246a74b3b8306353a476c8ed1a3606246b04b09807e48a2583c675160e2c24542496f99ca25bc693499f9ae2335c4098db4933b26744cf818d031633b259ccb391c4611547094b3988be114470c4b2d81de03dc66a4ab989f213dc55c4b2781de03dc0748cc89647352c6b48cf5193a35923e6c7cd1a4d2c8602b80fb011d2c6e70485a31c052c4e07480f71a0d2c262f2940e960f0d4c2f6892a96072c0c6dc8dc09607) (ReplayFast.packedGroup 6 0x105c4d285af0f022d8c661431b86de0ba413386b70d762604773851f075a4e3419742dd8cea1d3421f42ad8cea1d2c137d1c1282d085600384171efa32dc5dc8c29258a304209cc32f0769041e5d48ba1173a2e8c10a8ba48153162c2c685470a9204e409d807d0cea156c054856b0d9a1d2c38d91b5263a186c08385d504dd041e33a8353020e519c49540a98272152438b831d0e2a1c6403e854b027614dc2c3858f0ae615c45c980a9048e0ea438882ad164e0b744ce8ab91a8633947ad8d7885bb0aac1f740a98cea0ba456482850356267455c80a8853f3ea4150426f8f02388a09cc58b00fa15ac2b6858f04de163c2a385490a9601f433a874d027614dc16e88ed053e04e42b98bde82732f6ca0f864f06fa04e41d8429f8ab60a7a16ec58f05ba0de42c683ec85bb163c2a586750e9a156c59a829f9e1a0dea137c05717c249a47df829e827309b41378247091e120488287110ae604e4156c2ad1d6d0a7e75b82dd0df904e659a8b270bfe04e42138765036e0a7c18d4107820e2db427b8b58853f25bc05c845109ee33346678435199506ae14f82ab0c5d04ee33a807d08e2162c2e9407d827606ac09d807d06c61814238851f0cea433400380430b5e14dc2a58017198e304c5fc831f08b601440a6874f21f61e140d88870887f16bc33a8781282d0d8e03e867508ea3f5a083c4f916d903666cd828b05223412054cd4312e611a46b4407d827615cc09d8675291e04ec2c7807d0a3a15b424a92a1015204ec06c807d092a19d423a90cd0b1e19d48858bf315c502a621f8b3480fb036455480d90cea17f43e6813b01b2163c33b851f00fa162c376856d08ea14dc1b18ae50e5a2cd42a3897d0aae0adc2db85da80fb146c2b684750cea162403e84c70bfa1f8437686010df6193408380a908fe248c327436395720d8a3e6c56d027614742c7843e827317fc7b08785164604e443881111a690c6e6bb92af19c5070618d81c0884f1e643cd878513521f34967842719e91f366668871199d0d8e6728d691b7e0d8c6bc479d900e10e2157c2af17e9036606c86778cea2f1424ac583027510fe2a7919481b3152c09d8bbd17ca147c5e5856d0ad615cc06c89ba886b21c421a878a884f1e643cd878513524a5c09c436382221e743c389a905ae48e216fc1110f3906ae38a8bce827704ec557858f1302001c2d7867518da3314a0b820f002e2bbc5688b8b035615f440c8547196104ee2a58add1212163c557839117d2109c09d858f155e19d45ef82df0b1625ec6b487cd03163f247db8e030566469415b854917050b7e21f8ae4827715b42b5853717622f2c5f28f9d137606240c590ff0b16163433b877912f60b7c8a5878519ca160424a836302761b843978a62887f162c4bd442797d2242455786750ad61b3438d85350c36192c213836b006200d401b80c5165a10fc5d88bcb17ca2ce45ea88e900a2042ca1e8dbf041e388a21fd06f0bfa086421f4be99212163c55791b50ad61fd424085490c02193437d84bd0a422fa25f9d06f17f617f256ec54917b524262c78aaf17e619d41c88c0717fa16342c58add11da2422603c67517892ff62c7858d20361fd25fdc2191dd12fce33a91b5178903662a580d8955f19d42c6874a81e727744f089cd000a272a004c0f30011209e0798aae8ec318d4413428f814a0a3a08cc1190ec11e760a6879c97e318cc95141998332302a4a5c623129504ee0a5813a9387054c4e1498d843e26320a8c1ff2621000e0a8800285371bb414d48a38dae228a0a0c0ef028110fe376843e96db2db42798b5c95c72ae45714be98d7a44046034265814209925e7c6750b1a1d225e2c58b0a192ebe02a804f1a3d2dc604d90ea96c732dc4748bb893031acc4c04b5f93ee279c00289e4962b36cc6a783371b492c1e2ab8bf11b652b7607f949c80db026c0364ac58b462c52132c2651cd529762cf84870af11c1e560890c84ef09dc38349fda1c648fc95084e108fa416225ccecb1d9e0bda16fca5f0ca2297452f8a5b0c664b72083c10709710b7616f82dd011d271e4ee89c910e62732484c9df13c2277431993e88fbb12d45f9473fa2aa19f239ec32903c51c1e9168b6282ab11d475e40b3816605546ac46078c0e05a41964607865a3f7419841d59e9a07522ffc153029a34ca25cd1e7011d097e5e784b904be148c04f851f05821ebc2bb8b5e84bf097c25c851f17dd097e2c88bcf04be0b04986425f979e12e42ca81670ade3fe458086750e0e446c12f85fe897f088490844b9979e12fc25c819b0b22438a25cc6750c0e12e22bfc09f058239aa25ccbcf0ae612fc33a8bc50afe12045c082c1097e2f3c39f873b0e7a302496f864d097a148425c473f8afe097c2ca8bcf2236156c79e8be9082e23b45688ac51c52168c71145ff8bfe2b4458387cc8bff271c55c8e228aff2f3c16090f5097f2f3c25f819b058216447db44bf8cea181c2c8857f0b2a12041608bcf223619d4a4e85730df612fc23689090cea0b04a4e8bb504be156c177867715b915fe1608bcf0bfe19d4383911b04be15fc0ce857326f616447db8bfd0d9a1f7429a457f85822f3c2ff911b04be156c4fe85950ae64dec366871b0c361cfc3ee857e93fb16542c88fb718191ff66a7818b1b6517fe2ca8bcf058216447db857317a61ff433a87072236)) (q (ReplayFast.packedGroup 6 0x3c345318a530cba05ea051c643172602fc1368589236a028c3478605060a12f2377c6630ddd25f611f9432894b12941bd496f950a156c5448a8328ce29fa397d3f926e23c42251d09712de0edc2bd8a830ca21c9c44d8837102206042c9858714c6294c4bc84790c6a4f2c3978335094525ce33482e1269925be1d490988dbb0ea4a45437186e21b72407c80f1bc50dc67258370801f03ac00746258c3e18943484963890a2e424acc58512c52556366871c92a70614878494b840608346c949358d665314003473d800e105c4d741e38e7a0c5c0f1492d8d7653b4198492b8116020c28a4923872a48da1c0c1bf2949090e8a383810486048401c491f9f561a1c34192e888273ff4209926a9213140c8e9470f8e1e00c4961468d820a1a3426548e98c42189c34a48a5821a4b649d043f9a91a36b41fc8db2914301b48ce928890b317b4450484388fe2a12354c6c905ea1aa233dc1050cf51f7608187dd2635202e4fb855f13d91fae0ac814d1aad0a2e148828b1a011f363e68d288cf719ec5ad87dc8c33168c30c45d38d1e174a3e6c5a51a491c5e59e8a7889bb13744ff46818dbe19de3708a2e8c332c0c2d08d9d051a348a300c10321e917fe30085a10bfd025e04c80970c31181634091b287bf49841ef89fe815318fc05446018bfe168c6fe41f183e20af224aca4d092a2a8a2ffce050b4a37fa2eac6c120f116de31082bc8ae31b548d486f680d301a41c4c6b3071114fe4f78a8314364cbc51844dd87920f1c4f0406989ba01a2282c179123d13763668b2887df1c5c28241ab88060fe45c286f881a70624691406981a601a40d5891f02f23e741f78b4309ba29c448f81790dbe194431989d5079640043638a7e89bb414c56543efa7f23c448098a8915060edc53f8843150906ae03480d30e9206aca068df707de2d2c2c08b5d133622946f143ef94860efc6f1899b0b2614344bc8dee835701a40698749281a27545a183cb07da378a034c0d30e9205cc1f78069123e05e42cf84d909ba06ac766853f074206c44e2453f923e05e47ce41ab82e64c3c4a9907f0356389c70b87eb1ada14f44e941ab9f3a15f40d889ce80d3034c3a483ef0056034c3a483ef02e601a42c9850d0902193429f8677080a06ac6e2453f8c0a10142ea81ab8356445a034c0d30e920fbc7ce839700d10fbe2b88df682e73874a3540d381a605cc48f83ef150e05e44f78a8914e2275444388970ea2141e4638a8487df0fbc0b9c0d3148605cc069940b0bfd09fe31f895482e7034c521853f0a0e09fc06985b70c022dd42c08b5d0b263c34597819d02e605dc0cb8ffd084600e43888b0b0776377c6ad853d1bb51c4611e94588c030efc2c989ef14c618fc32e85d08b6f2dcc5c385b70b262daa2dbcaf1077e1b7444b8e491f0e2cda29fc0d31486141c13f80d30e0616dc3008b750b022d749f58f0d161605ac0ce819716fa0eec9cc8c871bbe356c36387e50a7214fc7b9886e8c0316dc283827f01a60efc3f18747150a378c1ba81a3034a49dc6ae45b781a62a1a283c27f01a6141c5a28b4b16922ad444388970ea23e4c5a3439b912e39243a8839a8a0f034c13f8a8716861f8c0b58a5c84ff034ca06417b8c7a4b72069c27f02f6141c48f80d302f2167c2db874728d516de33385b70cee24d420286871b8916de342893b0e21034e0bc8df10b4a056c2bb859f1bee37b41bd84c90a06136426f868f0d120e149a78de7175e34546d58df51bc2336c229820f01a5141e0bd827f005617fa282cdf10b4a37b20bdc7cd123e05e42bb859f0cce05ec38b85710d0a24b42db417b82f61d1c70e417b84fe1f3448f81790b3e05ec282850709b21d1c300880b132e1b44298480b9f9e3a7c58888af042e142ea1a86ee8a13142c284808e8f9b09fc3a3802b0ae11c6604594388e2f16842d18dea84ff09fc1f7c91f1dfa05e42cf427f84fe17fc13f8647048e0fbc0c087470cee51ac0ce81a30e2e18b43128481091a496c1318d7b1ada339c0da8bc88e2f19dc0ce857887df09fc38b867707de4fac33482e1046a41744b5934d1e1240fa38bc27f0b3e121c99583ef0e2310141fc8e051b6216943478dfe8cef0fe470445b78b42168c6ef8deb07fe1a3c6d4427f84fe16da300c5a10806376213fc6010c8e1d1c70e827f0b3e4b8452e86670a0a505408b902e84ff387432385930cee15e43168625091a496c131827f05ca143c235852d0da215a403246fb822e5052300c7470c02167c37d8f0c8c03140c977860126f11bee3a38677833a1812327c3c913fd18162d083f91c0d18063138261269917fe3a38df68bab16846e145b78e8e15c62d08df28adb0e5c521455794e2286c521880b151114764eb89dd0bc227621bdc67f06f510860038421103230da241c62b0c3a16bc2d981fb1cd2510c4a5447788ee120a261c4c31539131e9f18a88898729248b08a34892b51a4553447f951228c40028a4288d3130c33f862e884f001c24e849717650fde816936320a90df636a83bf05ea256471c40a781fe029a1bdc6850c5d0d8e42c8bbf1b450d4e6a3818919ed0c7e23a84710d290c7623892f2863711d4238869885bb001c22d844f195d0ab624c83f682ab19149f8413b877645ca054c63913e101f633a807d015216bc00384170276055415682dd06361c544d28b93000e) (ReplayFast.packedGroup 6 0x188c35d861d0d660cbc26e869513562be400b88e9241e24744948091063a177c2478759135202dc0f344dda91e0fea197c3fb126a156c2bd86230c561aec30e832f076a09f426e831f0d2a13bc5658b870b2220f41c344dd8d760cbc3a191c100fa472c510447787f6188c30e81690e8e1d3418f916c87f7188c30e81398d264782090c93508ea52142d792930bfa26ac10c821f176a477c2ad85730d7616bc2fe857b0c5618742d98121027209f423b92a10b1a163c2c584eb07f60e1c26e89cf13ba175434589d0970f18ac30e827d166f162c5654a07a4ae2cdc62e43cd86de281c91a40e181c20f340c6c187031a2f025c2c5af29e217f2503c6bb0b6652041988a069707088435b86bb0d6642d48508928855b2ee41568c2896fb2cb41964b75800e32dc0048bb896e753b435d86b316db088485d4b6ba42a0caa473ccc11882315c00b815b11cd2da64ef839713992d8e311861d15b12d7675b8be105c21bf2585c00719762eec585800896b308848624b4b8c56187413e94c913e12d265a48211040a31125a4cc7f040631525a3c007082e100c1ce91b713e12d162d78a1d143e28948e18b9714412d0e649840319052c261048b0892ef001c6498cc7177625dc6204b3d800e105c59cd4f7151929d6003844f08ae32a244ed43d17d520f644e85af1e462a2c5408a751532169c36f86c71079227644b889d0ea21d4c2d393ec95f309cc0654adf82a605645f349758d76022456f42a595f20a9460f427992ea09e2576c2210d1e4d62260c007082e18a430e84c114a62bb4a6e4975880a001c5d58c3312ea324259bd257080a3222305c62b0d7618741c7860b0df92cb62d990d49653068c8cd4b23983a300c0c18007082e53745d58e5718392c2e62081ff18ad295655e8007082e18a430e84c129ba30cc52a8a15039a27a257cc055009e2f42578c00708ae11646594aefa0a6276a572c7590f261dba571c21f065525c635d85b306de1c544b84adf843e0cac7484acf8ae60e224b4c1650c461aec30e8321076a25a45b4826d24621ce498594f8959b163c05f4abb80a601445ff41398d7616cca408138817b0d9457b40af8e760fc200ec01d0c5218ac17282e10ae62aeca7380ae8177007405d80bd15762b343a385950b1a4d22566c6230c3a1a4ca0c86969577164c2c593489357188c30e89aa8ce709b4065448380f2325a007c62b0c460aec2b983fb079a31cc6028c4918ba003c5e641fb8b5e16cc24181fb09be19ca474c14d02b230022e5d0350b964ad447444ed82c626dc71b84ec8bab2a1455d8acf159a18f42ea423b976a4adc11d494f8d82253a56ac4df0a191bee2aa84e285ff189c31086fa848b51bc17f82449357152c56a494b82d22ed41b240c5a3220312272c94b1355038e31784e501c52b76778859e95ab0c7c4da44d58cce18bc26a869686a70d4c0c2818319dd24f626f8f6e84772ed416082ef160d00be0178025005a08ec49e4ad188ca2b2e2598d1c9593191488249818d9a260417547eb88be117456f466d82b61faa2e5c8e90b9640d2243c5af090e19b24c8c085011248324a2c117128901f603e825e92d300b47e7899082eb25a40ba803895731b548bf86f8956b022c3014ab3807e010c69f4aaf83462c1a554c2df1ae9036606c8db31b260a5468649558c86255252ec6211f01093666f8daf049a3622528c10101f24dba4f6c54915650b6e2d082da8507040c14149af8cfe1f724c8c9350141000e028800293032e0475044db81fe136a097c08b025d136e26d851492df0f143708f651ded12ee1b784ba8bd30efc2f449598b4a264228ac4650a2912ee11c864b14a22b5431740f9820203e425d430d82f20c321a5c55f0695253e2f2942b1da22fc24a4c55f1fd10f561ea8f7722e5196e5ca865a928317944a7486f8d8a0d2a21bc6d50d8210da397c3b51b5903160628f8d018d131e2f283510782131a37ac3510de91c061a88dca8deb0f04204465b9e86112a11ec3c10cb641220f8c23d03e1182e9d7827c853308bc1dd82988a730ee429c46058d821bd22f4c3c9129114e636085388aaf4574762908e86e30f541b8453f9d2e112229cc2f927e64efc9dd85390faa185a263d0470d463f9a0bdc2f30bd100460088314821f0d2499140bf8b2a02fa076c3bb01d902fe05f8843021e190c0bd8a1b094716144c3417b821e02fc5388a8902f6164c5318fbd11321f3c32186cd231e16141c88531150a048c1ab86c526e628c2087c843021e02fc1d3840182f22562087c0bf1512210c53886df0a7e05e412384a2817f043c05f82fd150e2a240bc93f526e21cbc50189ef0cbe18fc189d2dd150902fe5218a8715120c4ca0580bf15090c4e521940b02d6290c54387e31511043e5438a8914e21b7c50d855708021cbc08789ef150e286c36483b5276a280c57c93fe821f131c51886c9151246ac541834905e629c436f87010302164c302942327ce0c4c44c917101ea1f3c3058315021e21ba2abc1790803155c543430d92820c341f084011e091abe1a486ae8c0b05e44a0830d07c24cac200d47f080117ae4a0823f28b112f6a008fa4880312342458401007111fe31a85ea860b1b342c2940482f71654542855b12de2a24182864308fe463c1d38a1b0d8a05ea182ca89150a156c54386c102f740f451840bf8b26))) (q (q (ReplayFast.packedGroup 6 0x3c0438b8102ce0244661806f08e2038406280a281c3003c00c8cc48147003c0438b810122330c05192192249031600b800f000e105c08186011a3a4a8498d808f184e13245eb824703fa26440ec818521860c24a5181d51879028e0078007082e528c5a5406f810e003c65a80911986001c2d780a323be32b403784f109322edc950898f0f7d01be003840d001e32d4661845b002e188c30e85af00de09dc20d86950f261ffc40d876909fa13242668bd70bce4a846138813176d028e00792251985024600785af29e611d49499124810f003c1c4406f8b5e09dc5b085b516c900760078f1f000e105c4d28623281243d408094cb2615003e2c2800f0af616bc48288fd11d623bc00e86c1202a1b5c2f0855b23450076143848300ba01642d788dd11fa23ac47785e116a5003e00e806f001e1aec30e86b30146021c1b7871d29da032c3478aed065647046488c3f061607ac5dc4087801e028c043851f003a01bc2bd8091018a53b42bd851f018a16cc8538b4f0b5e10fc8f98a97153a4174a678a0b18ae07a451b40c5858a03843478106812301bc051831105ba003c043851f003a48645a780c502ca486455e8007082e10fc0488b38818b032c4bb40a3810e007400780a30a3e03c41b794ed00de1aec1958f4f17da2d240628a550c56268c77a8913168e2dd2078c01d00de028c0788b62820f1aec19591c106162d12078c9b11221028e043801d001e1aec359921916d9021e00e806f001e1874359808701460dbc38e94ed125a032c576868f246647044f18c91187e09445dc40a3810e003c5a78087001e007405140bb820a03c2051c105126a11c44988b42810f003c00e806f000e105c2d7808706de53b449680a30e7a2dcc9198adf1446287450f8a150bc234aca75820916e9028e1b7919126cd021e007801d00de16bc2d98b630146429c3a385730b2a021c28e81b12449028e00384171efa1aec2d78331014648cc45d8a23143a287c2f0801715be2fdc61f8b0918fd028e25f8934803b003c133806f000e105c0518b59003a147c08387150175041e1338b4f01c3001c20b80bba3e653dc547401d80de188c30e80bb001e028c5ac826700de18ac35d85af0b6215cc08389b10e8e1d3437e838f05ca09b417094b3003a2f1c2c685950b22005c10a8abb11d2038422587ab0841041e311861d0d2210fc59e40a38ae6028a078c4711261028e078800f014619cc08286b70c4618a435d86b3126a162418e93cd1252152c27640f1801e028c33980f10ae618ac35d83b50dfa086c5c189c081e315cc037800f04ce03c41708bc7014619cca5982e3048e0c4416e82a5000e010c49a88f10292058c0b48017123a041c4de875881e31d348f040a380de188c30e80a301771c5456c40a380de003c311862b0c3a028c05d8573010e03c48e040bb8c4618ac30e941f017603c634889b10df902ee0038aad283e099c8e0884d17ee32dc6148c3f17b231fc12d804f04121d6a051c06f000e105c7be800f04ce188c315861d0b5e09b42b9893523be0a9404391c10d220b843a389b1178e16542c88b5d0a3a2c9c493818d02122272043c00717ee0ab465b406f8b5e003c921861d0d66021c38e94ef011601bca7985fd0c561aec8ed8573071a028c260858326cd028e31586bb071a1874359871d23b624d457880a301762af400e921911d2503459140bb8d7616cc85380910655028e54285af143629fc54094d7150d02462d990a705c2533c1238f170612239a043c00f00de16bc2fe924329e6001c20b91db150a24d45ac80870146162452993cf1a55021e00794f300de16bc92191db126a2d645f68a7f07221774162857b000e15cc5438639120222347ba87bb2686021c4f781cb0122095c0048cba812329fc31c8a850c2608a411592dd1406290c7818386810f099c03785af0bfa490c13694b31615003e0078091010e02ec1b780f1019648d490c827881e3003c04380bb0c3a1acc38e861d0c461a548f88a068177188c30e87150271021e048800f01761874359871d0b5e021c090897112ea2ad474840878122003c05d80870c3a1acc38e80f106de16cca40862b0d760e340f381e112e1079e4d18a5483c30244090c16522d5021e30e86b30e3a0dbc2d780c512e24a4c0438589018d02ee38a8b84801f02ec00789b1140d02ee5c283fa801f024428f861d0c46024409081e70d2a078431589b1049602ec00785730df9003e0f089b1012218ac30e800f12be09f205dc6b70d660c9c5b3808917b9003e090862b0d7618741c783af064e09f491880bb013a069c0fd800e849726c44b4928f0c15079e0f080910ae618ac4d887470dfa079c58781210c4618ac35d861d04fa2b3c05d838f15d60aec5bf81a7001d079e11290c483c353c4090c5af0bfa092a048c09103c218741b7862303ce0f3434a8121065d079e2d785fd0242079a0f0c0910e2a53c438a826e82431aec2d98b7d03c1024649a81210122188c35d861d0b660fec216832d0e9a0c7c34a847703c2077c5cc8b37176910b649a80910242188c30e816904960c7c23b8b2d085a0874a5f44778c3a188c34a862b04f60cbe065827884971d341fd41e78c561aec30e833104f647046348c91187e429412589e28243024449a85af08ea4a4c91a40918ae624d4090847723be0b7400380430d6e) (ReplayFast.packedGroup 6 0x36c0fe81af1b4a13941088757037a371c40b813f04ba022c0fa8b0707060abc20981c10c3e078c35382750cad06be06d82e6830f035c29285531b6e155429b80db030206140c38d0d1b663f640fb84c11b86114c02a82b3035e178a159cdc308a604347b541f79b4a07f427282110eae06f40fb82b31b8e17247f8452581b606040a340159e1e1dfc00a8f5681b7035c6e18181005a042408a811b1ae206140c38d0d1b6613342d884df09ce36fc6db85a500aa14948cd81451a76370c04180db0566139494345259b86117408a8d3b021214922d8c11b1ae2061468681151a76042401680d71b86060406e808301fe36fc2d2845d028a149629b8f6a899b039407b80dd09be36fa265c14d02a6353c260d17b1a750c3e15d8d0c8197060415d4007a462032c8668acb0c8e001a11bc2251231088e247816b044608946d28159043e360402082191b26014c0fe8085019203a41878237018e16c211bc223044a36940ac821f1b0208646c981bb0112091c26585a1046e370c095852509822c02265c1fd1f4606dc66b879b13221e9418481ce846f088c04280770b4250642658dc30c8e001c29184cd09b208dc4b1430f9a1a35c404d8d3b061e22922d8ccd7093a36d42918dc30b4216c41b58db68b63114c00992bd053a353c0c085372691034e0698d66871f190c1c7447d866650da225c39d0eee2892050c64508fa199c7cd80a1089646ca262c49b1cad0b6e49188a68243044419d8136803b024c02780ef007a007495e40f9898a03e409042cf80ae016468740198a720062043c761010d0b362cd80be81230efc00840878ca218dc1ca822b010e0b5c8108869081219f4104845f02b20502008c0910ab60bd41c986150f9e1b141ab801083a31b0436a93ee82670f7437086c905e60e7c1a482cd230a402c7c987090c123b244b7889902661f3c3eb90d3062a3e0c10381bb03a243cc8a642cd86920e7c364927d081218248cc87ee827739243a885cd027500661cb822f1e5a39743f68f3711221f9441987d705f20eec37a86c127e6259c9718019059e0b3416d418d8bde06322d7c63f0e1115163408a7d0db22a92275c987215906362f484ea82c706340b1453f8bba181227ecaf3149d13be368933884df191c13744ed9dc252945b544eb95f60ee457e44dd92e60cfc7d58f4689af0e5c022424b849628f2017c5391395001e003802e8507001c14144d5800e2b72071c00701c50bfe00382fe894b001c25244cd800e13521bfc00706fd03e600380f8898b001c52844c1800e27b225fc007135d12660038fc683c7001c0f14483800e247a23bc0070e2111a6003945888c7001c33d444b800e2d6a21fc0070fb90dee003837a8873001c784442d800e5052213c00708d1099600382648383001c0e04275800e09d2210c00708c5104e0038e8c87f7001ca03426b800e09aa131c00704c50476003811c87ab001c3e243cd800e514a053c007014d07be00381ee871f001c7824389800e4faa1c3c00725f50e0600393de86fb001c8a4436f800e212a1a1c0071d0d0cfe003932a865f001c77e431f800e3b3218ec00725dd0c5e00388ae8143001c0504311800e135a150c00705410c2e00392a485cb001c88042e3800e0c5a16ec00723590b1600390768577001c8a542ad800e447a152c007220d0a7e003910e850f001c722427d800e248213cc0071d4909de0038e8284e3001c750426f800e3a52136c0071125099e003862e84bb001c35e425b8c662d5212bc40d08710946319863d14b1092e515800514b508a636a86e1146d086e6888cff067233c210ac007163907ee31f863d13d105d68d8817483d7191c0f541f18dee255c37c41eba026243c0eb418d8e56419c844818c82c7058c39541e782ca0c8c78b41e18db20d4409a8545068507561e1861681fb001c07e829e83a70efc51441cb9d963b8c33b419393920e7c4ef418d8dbe2c120b1c6d50dbe2b1a09cc6510cba29a2090c27126cd041e1cc86a881e3197c1ea40ed9c5a14fa070d37908250316484869881470e5c3f1409187260df2043c3950ca901be33781f080d709741c0401d809e26b200cc6db067d005e1cb80ec802b054c379401388a62452007c63f0ba1001e00985af000e23ac47e85e111dd001e0098059002e120c02e805b001e001c20b8c11195e053400a848f098a01ac40c40158026003c1c48bd30a6e00542418073004a001c0608bb9093a234200ac48300ba0b7402c801700b6013400780070086303c6298cad19860534102840d0b821e743a74013801e001c20b8013002a1312009c087001e01bc0098b81003a1ebc29b8091000e47040e9849d1776006418e89ab174e2e6c5cf814d031210145b88bab080e2e849478ba8803b004c037801d084e074a00ec00f0029004e0378087001e2e04009801d002e1ebc0038091177212744678cc70032477c2a58c6905ba30445048b8e8123003c8e7401d810e003c5c080130f5e532c2c594188027021c0378007002632dc24b8192802753440fe85af08ea4a4c0078b8102ce532c4bf8017000e007404885a3189e31e45d991df00a6056453a80128123109c529401d8b5e00742fe406f810e003c0038043082e005c5c081670122330c22d806f134a131423887af0206257c29b808f184e07f42a58c0f00a205347e182de80df)) (q (ReplayFast.packedGroup 6 0xd1c557409f833e2c1a029c0531b6e06040258347091e353c0a7807f1ae2027c68681a5160d027e6a780e920a2353c088805503fa14f46e188191b6a029429187791a763d84059842b2185014e0298cd7091e36dc02581fd02b203bc04f8dbf095a20646da409f9b6e01540c08451028244ec6b88f61013e4aac0cd8d0c813f066c3f84053891e36dc02584b3096e36fc6da815901ee07f440c404b83fa0224042808d0302369448d821d044a364c6c08dc70376012c06280c31b7e03b46db809f091e014c25b8db51676103420e88030ff61ed44039145250a0a1426492030fe1014e5f18dbf01ee36040208d9300a6371457f92bd02b6054c6e18d3b0a462cec9b285d916f1027e6df80f7044a031410e8d810082021404680891236364c02981fd013e371457f92bd02b6054c6e18d3b0a4636d459d8b56813f07f404290f51ae2027c0ad81531b86147c69d409f81ee0104029874f1ec2327404f40ed9b4a030c6df80f7044a012c062821d1b020104042808d0112246c6c9805303fa06040768f0f0eb21e7c3d2818b02a243d46b881950a4e171a0cacdc71b0236d49898247018d05460c08da5018636fc076821d1b0201040fe822500960314042808d0112246c6c9805301ee3c3c3cf818b1b8e054425b946c83172b146e241519b4a089402580c5043a36040208085011a022448d8d9300a6030c6df80f703fa03b43ac87a524e60c240a8839d236a091c39740ed829a056c0a98d4f1b864a7469d40c39b4a089402580c5043a36040208085011a022448d8d9300a607f44c58db51676030c68e91231596123c25a8675288237142fd866924063434074818b25ca03b42058537083a033c3c98dc30eb215340a68d4e8317371c6db8be3081a17d4429841c8187369410e82250096262c59d8db5018a371c042808d0112246c6c981810992030c28b848f031636dc2068ff32509062e6d2804b131602140c08e810187132410e82251b6a03146c08041010a0234044891b1b26014c6e381fd1f36199c8e280c30316424c6b88d0d21861dcc3fb875d250a05340ad8db71a9e26dc6e140c59b8e117c22d84551b7e36d46db8989237a1044062404b9b4a08746c08041010a0234044891b1b26014c1128dc719ae012c0ca81a3033a06946a78d711a1a078c22f846108b611546df8dc31b6a4bdc6db41e381de07f4042808d0e9e4b140a08f611b7e123c52b84c90a1d06560a681218346353a025ccd7043a36040208085011a022448d8d93037608940fe81811b660654686804b0342353a025c18103fa021404680891236089410e8d811b2606ec0208cd71b66065468680ef1b8e05340258dc324f21e2c09081af833635c2025c14d1b66335c07782251b8e021404680891236364c10e81fd009626ec69d404b9b02010402985231b6a116c78787590f161e9409093131ae24a3c0254199834234320cac0ef1b26014c6e38093052a4a343b987b1229e07b419d85bf17c6353c12c8dc302b622da053c4df014d02c610880b0831703bc0748cd721263432065c36b1b6902e61918332815f132494440a58a4643fc69d409fa542343204bc1991b8901fe0528dc503162bfc065809702d21b4403f819d1b660f3c1388e3680ff032c6e2818b15fe11c404b8169011622ac03f8cd7013e040c95f808f0f46275c10e8b3a80ff022c6e2818b15fe4c3c68680e90196446c6a780b9012e024c0ca87712556039c2648285035e1da43be807f1a764a3c4ca81ef015e0fe20d7d2cf091e15f428690cf13bd06564d4877b253601fc6da85231a75062e0c580cb0172025c0458a1b017e1b4429b81af1a76283c6a781950a9e36cc0e0c3cf04b906be0b4811710aa265496b8523225a2cec53f40cb835e032c6a78dc51b8616840ad80b9012e022c0ce819b1a1a03a40db879b0ef601fc69d928f07f106be6e28dc3033316840c5c08b13a9032e05c80970116032c36881970239032e0cb89c881730c24052c35f012f022c04b8da513960d444ee40999426289c43d8a10812f0674583408b81161cb42b981b10196335c0cc818101161cb459f81c11a9e4c3c6df8187014a133402887fd0996371424d80b91a76025c7878b410efe132403f930d0612476204bc08b1a9e0604265872d0ffa2cfc02880a5099a06640d880cb1b8a02e469d810b19ae0d1c9878dbf030e062c6378c6b01320e4420480970fe5026604587fd167e06640d78d4f0302132c3968051014a13340d880cb017234ec0858cd7261e36fc24d818718de31ac6d680990efe453205cccd7261e36fc24d81c1030e029408b928f10aa3f3c0bf8dad1b021b4410a80b903fe43046c940b98eba398c41a83e881331dac40680b909f6140405b82490ca6026435541af841608146c089bf1b25025e24d8491229a206c3bf84fb0a021dac3298827016e18dc04b40cb8116032c59f41998302022c59f81af0116353c59f81810e5a078c57b87fd06f20a3c69d810b0ae637146d2930f1b7e061c05284cd00a2132c24d943d09ca0d540cc9299254d078e045872d167e4c3c57f85731b89070601e81af8576335a0c3c45d08a2115c6e18db71b6a139c2a38ffc811706c40c080d71b86149429b85531b6e45ec69d803f01b6114c02a84cb01160a7206dc0f701de03a46df8cd723ca3432045c1810a4a15540c38d7122f6) (q (ReplayFast.packedGroup 6 0x157c2b18dc51372353c00e90f9006f15cc6b8401d801a335c077803d0002132c3bf8f0f03fa0d646d2811d02c21b441b3400d811600044ea85a50b4236fc6e2898b15f2001c2398b3b13ad000600e8d0d035e0074686800d1b7e03fc0008cd701de00f404f8763135202746e1804f1a9e05340288181022202542fc816d091e1a7c6db845324f61e2c78781a509be0fe46d994190772371c923843d040a34ec6c080531b250036000809f135202746e1804f1a9e00746868181006e35c44cf89590a6e14f49338db6800302746e180011b7e16940064001803a34340008537013a370c0278d4f0a7a36dc9338db5013e1e4c34f92c30063123c20584fe801b00c4000c01d1a1a4a84000878f104202746e1804f1a9e05340c080371ae225646df898b096636d46e284590b421592000c01d1a1a03ec04e8dc3009e353c000818100fe0034165887105be36cc58a833b021234ec6b88d93252239e419287b709c1027e04e8dc3009e353c00e8d0d03021e1c05280fb013e02cc165887105be042469d8d7121ea3a2c73c84471cde1382059c78700fe36cc0278d4f001a0cec6c980a5013a370c00e8d0d0a6e14f46db84e724060ac415a80b31b7e169405f40b3853e1a7a006c04f1a9e00746868181001a06ba052c09f19ae1e1c0278d4f003a34340008181033606946b88db307f2003404a83b9218a06440528794813b007468681a5009e353c0cd8d71022206040a6809d0f0e04dc58a8001256d027600e8d0d034a00043c980c102ce02cc07d8b21127e11b423a8db71b6a371c206809d07f102ce06089a9003a34340598dbf0336148c4cf40c18ec61dec0278d4f003a34340cd8d710222060469d88090612030466b809502dd030600e8d0d034a36cc1fe8da502d200048eb8b20813b027407d92a11cea123c9be8d80816700746868001128605a404fcb0700ff00740d28d0c809f066400ec01d009735c401bc57300fd00c629b80be803b00c40628d4f01820074142809b01d200040c0809f0f2a1e5c3c4877505be00340688037243e369201bc4c90a6e00041a3833915ee364c19381f31b0200dc886844d085602ca018c01d009e198406180c51a9e0edc0608001030200c41f28fef1b4a027c3ca8789001a0d241a8804b1631027e062809e8097003417c804b08063b047bf9172809f03146a780e9114100c606180c51a9e05ac088814d076e030400e8285013603a4027800103023c3403688a121d61e543cb86610f121e9c00680310dce36940258349069a364c0f9876d037236040e78041221a2204427801b08562c7c3e0847b0a32106420740c58346030e060816b0192069c00e8db3052a364c142800109c6166c0f9947f0319030669d810d01360604052879502dd02ce2218db6814b34ec3be90f8813f01b46a7401d917e1dc400e8d4f0ec601b2029c32703b6091c139923919ad00760d1801d117e3d843cc80e9160e1bec08a81810232506c2a58dc304ba1eb42948dc4803b007445f87730efa34ec0a993a10612068c89f8b06803b22fc3b887630136060400e80c913fe0ae46c988bf0ee21d8c3b987a7013606040298da500620c8418483231b5a360485481a31a9e04441ca816c80a7364c06489ff057222fc3b9878903020484025c339001900c60b2800106b9007669d810d02dd00360a690c68003012c0528001033a35c2000c031003a0004042808d001a12cc25a8dc500a616846e184d91d02151c2fd844880a700c400e800d095e36d402180531a1a03a4019804b02b200040fe8181017e4af429b84591eba370c2a68d4e801b014c68680e9006200745668dbf091e07f457f85a51b8a370c25b8db508ae147c0068d3a80a7012c0ac8031003a00041a381fd010a0604270864d00a636fc059809f240613a41328af6816703dc25584a91b8a36d42d1804308ae238c95e409f80960d1c15682b7160d014e04e84a709b60cfc2994031803a123c02583470302335c04a80310bf21d943c88b07033e353c088816e806334340198cd7003a123c000804b03fa0214046818102b2254c72b8141099213d46df85150c8a17ec2c78448803b00040258085011a060402980331a1a007426c850e803b03a40ac81fd010a02346df809f003a00c426490c30ee63d843ae8799007e010c0c58d3b0a4e36d200ec01d19ad00c606380c10062110c29b80b30aa6353a059c0e90222485c3c58403221a36b41398d80813f115c065405380021a7c6df92a119ae07f40d08d4f030e4b12000c0b31ae2014c6db804b068e07f4042808d0302000466b80c3018a34340768dbf08a24b1404f8d4e81db0604046808503fa012c6db8053016635c40008cd7018603149798d0c818b03bc01e815901da03146df40ed88a20072062c0550a1e132486187730eba05742278dc30a3636d2061c00119ae03bc01e80b3009605646b880531b6e07f4042808d030237140618d0d018a36fc28784c912a6430c3b983070446371a061c04b07fa06946d9400181860002062c18b1ec64b1a061c04b02b202cc6b880531b6e01540fe808d0302001c950858f1b7e343458980bf08a24b1c2d287731b861d7428f851b156500066e2804b02b202cc6b880531b6e01540fe808d0302164c68e8dbf15fe114407b818b257a1e643c880008167067402580a5868e2c1a029c0530096) (ReplayFast.packedGroup 6 0x27420c6c9d5107e21f42d3857b222216344e48e3b13a5025e33a858707020c7c8888096831727744e2818b178627320c5c9dd06d2062c4e486d101be4f2473b89ff1396131c4ec418b93ba16ec4eb418793ba19d408c89c505ae000417489cb270e27349e48ee713921ba4362935513b104663258eb4812f025c4ff4025804a0462068c02501a105fe01281ea82eb00940ba40bb804a02ea0b7c02504850576012850482a30094a144069804a01a20a7c0250a1102ae01280aa828700943d140f9804a2c42047c02503ad01e6012893a80ef009449c4075804a24ba039c02504f9017601284848073009401c405b804a023a02cc0570e620c5a02bc0590902015a02cc0590cca1914349869708e6017479e929300b5017617e86d10e76097202dc47305fa0cac10f860280b30bf47e68059228e4dc42764059804a0164332893680b30bf47e6901323620bf427640578cca19141bf8f0c8093194439f40378a261c9a014c57b0c31009e39488610285009602d83b702a2241403a807300ba00a403b8079004a230c013864b006e015c83d882f11e61c8457b88eb0d6223f445c80fb00920bcc4ff82ed0dca51c4477405782a2241402b80270e8201b438340579186016c1db88f511fa0d4402c89ff098e23bc335805680b3230c47e835111ea016c1db814f00af243441888ea809308d413d8281055603e2013c027121a22c4461802500b601d4039807700f223f4383836506a2012445c839d28060b3c45a83e1115501260a889050092009c383804d8c86128a024c8c3004e2434458802500ea013403b88f51df24cbc44d8897113e22f43dd88371c921d5402980df06ca00a403b81dd0655009e02d873900ee01d41b2802502a224140398af712aa0bba012c025004e232c1c88151120a01d4039807700f2230c02b88b1075622e41a4870700b619ac1f388ef009227fa02bc8c3004a009c465805b1f0e1f9c3e180570cd60f9c477823d13fd015e0128707004f016c0a8890500ea01cc03b807907ca0f841d483a7121a27fc45888b9280623f2012c05b004e009473688fd00b222ac02b805b02ba243439c8b3482bb054448288ab02ba0e9c560415d80ea01cc02b805900ee01e445c836706ae0d4a02dc05b004e00940ae817f0b2a1c1a0aec05700b22674a1388aa80b7016c4558179284d016e0a8890500ea01cc02d805700b201dc03c899d0ae6394c45c88fd06ce0d5c46183c31aa6086a0a8c15d11ea0544486816f11560f2ca2e88991066230c475882b11f905be0c3816f0316230a0c3c8c30316061c465418b82a2243447088ea830f057447a8151121a3be444b8751222a22f4382937127660ba406d8749000105be0bc88ca82bb057445588c30b1e23942c988d702a224340b788ef1e46225c724889b102a237447c8879116a23441c485eb11624c94465416f82a2243402e805b286a198c2ed85dd0e0e23f43f086b90d82230c46e8edd10ea4fd47198ef313fd05760c087f882a316543fc414f80b6015c3388b51004e009402b80590b2a05fc4558739133904be32e827e8243194c7444119823e0c0c0bf40c1819a030207dc3510692288a076c2c913e9036e16889fe81a31b44499825c8197037c16240c58ad20312063c6650685031652680c3873e0e5c50940c19e0e1ea4329847909e61342059c63d0cba1bfc2be8f79111a221440888151c6639647d08f01204e1c9c19a82930d4a216a052c7e71136432204fc1b1002102761e58b32812f271c4ed409185d20002008cacd0021022e36a8090810f0e9c84e401193aa021c2c2917728aa1b345428a1b14860ef40458a890daa0042045c9d5010e16148bb8a43077a2a14a2a8a1b06ae192c75a943f0d9a1644a028a8300fa21cc2988a0323e21cc413c84991f9e0e0428889791b99021e04389d50b0a1b3454288df11c62a0c4f78643280a463c54483910796422436a8899113e20cc3aa884312ba286c3628357289a38e4a0187b3081211844ff82d5047e07c429b84d4810f16143668a8513de021c54486d522de226c44c8f751066283453f40878b0a1b34542858d0b22097c531852d0ca60b5c20b936b14fd01fe797870880db16148bb40538ca20efc0438eda809f02fc4ea404b934e049201bc07500ee0d92006c32303b500060258001001a03bc074804e801b000404589d5001a370c03f8dc515fe11c40068dc3006e05ac03f85231b6a37140298d0d0136000457f80972692353c450806d09921e5c3b587f52536347466b4097801a370c0298d0d01360004265808b0a6e152c8758d4e80ff00346e1851f006d014e01b800d1b86147c0298dbf001a370c00084cb0116371457f84c519ae148c8718db50992115c24b87a080a700346e1800108e2029a01bcd3b021a43e43bc8791000200dc04a809b009f0c3c66b4037811605ba006c00d0002022c4ee401da462001c016812e801b0034045800113aa22a42d0855f0ac6371400e8d3b1372353c06d80370bc62bdc0fe90b4803b000404589d50b4237142d28dbf001a36b48bd8d4f003a044416f878713521d8c0278cd7000e42dc57b404f81de0b6a00ec0371b890036000808b001a335c01e80ef003a025c4ea88a922f627742af85631a9e013c16f8036809f0004265878b1e1e07f41ac90c51b49007669d808b0002275445489dd0b42))))) (q (q (q (ReplayFast.packedGroup 6 0xe8404f81210042194446d88d903523c945178ef706c2225c108834f0ea2072e0f5885e835304844308e33039d014e0908053004e29e2029c121013e013ca2488971c92226c41b87bb0c6e0b5c36f804909ee06a401780530b2605e44bd8fb914d9014e04f802f0b2623540298a3e8353027c01787ed1c663be40d481ad9f7a0bc20d4c7ed1c663be40908a2e813f048432883cb013e1fb471981ca813f0f2c090809f035229ec1d081d4835306a499781ad036207b20d6c09f004e2a8a0d4c09f0042009c51c83cb0ca23b8c44b8751113621443dd863705ae1b7c024845f074244547c98409128e06a40d6821106b61f7c40f84291e1d07b61e586511dc6226c3dd80210c6e0b5c36f804908be009c1d093ef0812251c35086a3035206b410881ed11823aba0f6cee311321f5c36f8489068a3d5a090c121004e162c5354121804e18dc16b858f005e403444d883702422a12010c63705ae0bdc4308e331df20084806802f0b1e3ef451740218c6e0b5c17b88611c663be401083cb0b59008631b82d705ee0084430409180222a1a013c63705ae1b54048802709720f141e481ed13fd02462f681ef072a024452241ef933217b451940918bda02444cc8a32812317b41238391073a07d404881f303dd07d633a86b483e74d7c50e41ef83de07c604f802e83df17942ee82d7048e19d43928745012200040f881ef078a0d441b0938d1ba20e441d0844b07c20a8c1548a99116600bc2eb84e328ed07c6123802b1332074c0e88a3883df0b5c33a87250e8a000412381f103de112c1da8f1901f6372a0f8c3b714720e840e841ef85fa091c33a87250e8a02449a58391147207449fa936c83db0fd451c8a290c6e0b5c36a84b9076e459431b82d70daa0bdc4328833289a28420f5c0f7057d062666781891995078e2af86c10db214dc0f1839103d6222c4199055147507ae7c98a9283c71c1436081e328f24f1c37c88770ea240e452f91572935078e38287471be628ec4a5870083c3075c0edca850a7228c20ebca710e2e065453e4187877e08ac1ca93f682eb0eac417864b030e0c7c047417182e205d20eac1d114f1073e77c8a2e839b0f5c00741bb8afa10dc27c86350ca220ec43085a70cfa19e4230815b01ea083c8424047954a28ec36d8351037627ec85e8a2705e60e7454986cd0b121f4402384170fa621fc4b28e3883772a9436685890dba42b20dcc2e1046a50420d7c10f1475069e32f83c714ee27d45108a8d097a3b8a0cfc5a10b46348a07dc0fb146e03ec1ab8a1083331b8435740cb8196284a0cac1b1032716540174191836200ba0c5c3c3026a075435681e0828f1b043ed4145a69240cc0a381450a5e00d44c140918cea0b5c04841878c4e1cdc751413b8c8e023a013c651004d03ce3a5882e802f18cc00b80f310c62682079c39702750176334934b05fa1b4411f864704de0b8482e9333201e017494f80f184ba2adc15e4097873e421c7c88e3c810f3b748558f2281031b2431e844480db11742308e1080af189c31080ff050d00be03689df005e278402b88851c66518c4e5406d805e278404089c9010e27fc07089cd012e01b44e240e185ea0e4c0784097805e278404389ff0cbe02044e4839d059249f44e54087810e00bc0794087810e27141d4808113ae025c4ed8669071e0b8482e911313fa11f204bc087138a0ea401789e126da192c11f907313b9021e11f8081139200bc4f0839d13ae1b2c0e689cb265e434c4ed87cb0c8638cc77b865d06de2742040c08128aa2712040c9d5005e278404089cf010e276c32882d71cfe21847198ef91395021e017809701e600bc4f089cb0dc2190c4c3808713ba0d447158575071e27fa04bc64328a10206017919301e5015e02b89cf13ae007c4ea405780ae276c01789e109023c340b580a3139a0f344eb802f0e0a1b1c7c9900b03264edc4e24057805e278488a89c90da2015c2bd8f0d02d6028c4e683170da621744eb889b11323dd44198a0d13b9015e80a89d680473c340be8023004900be017809713be0e840c98b6903222712017c5910102015c04b874d13a22774070809713be2774360802f138a01640c540e1939e03840c3408193921634040418b939a4ec44e5408193a6025c4ef802f138a38fc445883303162752017c09713be00bc040819185fa0e947e689cb13ae27fc0c689db25ce27720c6c05902fd02064ee802f0472025c4ef89c90d92063404082f31395063604b89df1c7a520c4e780c713b502064e48357012e277c364888b0f9e1f5c419831513aa38ec4dc81910bba14749c581e513961b6c1a0402f939a27740c38097005e277a02bc591139606544ed809713be2774360858d13a6063404085dd25c614e443b89cd0ea2015c0c98f9313ad06564e580810bba0654432809713be2774360937e832b274404b89df010217745f889d483234b8c4e5418d939e061c0c689d08103274404089cf0b1a274c0c6c9dd01c3025c4ef86c1031902060c389dd0a6e275c4e889d50902157c2fb85830f8e276c4ec866528823c2c0408fc108c603820c6c7db13a9062e71d89dc812f025c18289da812f27544ee80970abe061e2c689d2812f061c39889d513ba062c04b8bad139e06440c689d9106e250204bc1870e6a025c0c54191830e1cd44ee818b175a273c0c6847f0b22) (ReplayFast.packedGroup 6 0x113c20d409782d215ba048c1691375023e2b28537009d02061108080801700fc2b28f6b105220b4005877b1e1e0d54094408188d60414144407f89062b5449e84df096203f203dc03524e901ce039858d003101ce0488a710092076c52140198092210a008c049148601cc4ff8a1b05ea02443648011162e00645418633077601fa039c07b13de006454180730702294c2c8801e80e7024450d86c90092004458b8a4300e62a2203dc0491486286c04886c900222c5c00c8a830c6608ac03d802f1e6628c203dc0b70092290c0488a1b0d92004458b8073a49228c2024ca3100322a0c0088091150a1b043a6835100e627bc0248a1b021e445404f89ff11162a2441983e3273e3cf4540407386a202443608019150600849aa9175151201ec5404049809227fc5428a3106a200645419013076e0f8c53f8831151101265428a3100322a0c04892e714fd0066059809100e6290c1de8049151200644f7812f14c6162c538839b110d00660248a8900e602442b6801913fe08d41c4843914a6298c31e865d062501260488073148600644ff80b301020e245298a85009216f4518408193de024431f8073148602cc54286c128b628c2039c0730b2201cc53f8011065e3c44059809115123e4c442858b1c66221c5384073812200644ff823f08d2294c31e801114c601cc544865d01023c44189407394c6023c00c89ff047e11a452980b30302004404883e30092025c1c5864700e5025e7df8fb7216215cc1b1408f803227fc11f86690166024404783e30b1a3d1c1618a71150a27bc0f288c7111a222c42887d710461b8c54086e90261023e059809115120f2c78088970ea2020428389ee810300644ff823f08d219a405980910c8e023c05f4019816606040088091050a0f1c00c8a43012e2a2432f8a850e8e1b0436a93e513de0cbc53180cd01023f241f88d1a810302449b88f0d1436020452940bf943604cc51840978cca006452180b301222a1436080bf14e228c41a88eff13de030450d8097063e294a060c0b30302063205fca850032290c375831714360d5c04886c10cca02cc1e38a3106be3bfc4f7864704720a140c0859701c6298c0668d110e72344a00cc09111be238c00c8a84816f16545444019803228c2059c9d50b1e013a024c57b091e01242ad80b314621b44296859114c62a1405b8a811d5a163405f8a71009e051409a853908660f0c5218d5f1aca1ccc18b40b78da21ba473b831701be16340f040b38af601242ad8a85091e286c1cf8e3d11161f3c4198a3106ae0e7c36082f315b60c542ee81230a5e29fc1b594d71f822a02024c591003e2a0c54286c10c7a123c02488770ea21c249ee86650e0a3c4409d856c80931b049ed4037833a17fa00fc0f3018202dc00f8aa71546014c44d88370c622a4200fc037016e0124065801f14461b240598a84803f00dc02488fb11ee02dc0d480eb062e1b4c00f8a8481d700dc0248a4b146e238454740cb804200da00fc653003e3cc40dd400f8da20c24376904d0cb2032c1e7800f16bd01260248037016e03ac44d88370c62009c4f840eba2ba02da024c037016e1b0412380b322ba226c41b863114fd00de0608aa50d8202dc31a80372726219441992e3147500de8cb8aa4803f18d436f80491f7a226c41b825b041e11e4329881509a203ac267842b00aa204425088970ea215f401b801f024e158457240c1a8be03cc05b80c113fe05ec048858d14f617dc548417b816e11e432981a90c6a1b040bd81470afa40e47a2894f111a158c4088815106e127c2678ffb04ae4a043b7417b835202dc3388479059a00bc2c68a710b862a04374847f0fb2209437486710263062c51840c18326030405b40f38d9a161438280b70ca606a424786750a1a02440bd8195026219d43a5871b0c962a4c4fd884705ae105c07941318cea1c9401080530e96226c7109337026105ee33a817b154a1d2c010871b0c9627da0bdc70502eb065404841318e36192c4f841218b1e29f2079c48f10824d9c6df40b794d604c453780b7026206b45368a6f0cea03cc0908a16826306b453681a90c6a123c33a8131145a072c0ba8a1706be073c1db83e313fe4f2c263886502f6299a0e7c3a90a1a2e320e5ca2d039606a44f5864110ca20cc4158a64826306b453681f1035a29b40e789ff147e06a431a93cb10c21ef414c80c910c6392443287d7145a21cc50b83bb05f24e1c42b861713d605ac09893d5105d073e51f81a9091e19d42868a63039e00bc2cd83e714c2097c2af8dfd077228b20e7c1b114c5072e3288a6f032a298a0d6ca6b0352298c81c857d111e1d4c48b88d511a629842c6858f14c629bc01781bb1c6641ac51641a9891e25ea04fc09f2229048636a8053113220cca2685ed14c902de01389ea813f2214719805280cf163c01740539df21944029802f079640347718a2f0b1628b2029c6510e4e163c34040218042225c05b40218042027c02981210dbe06a40178067035902de02981211f7a008404f86df035216b2033c2d70c6e008404f80530742048436f81a90f721d4442f89470ca2226c41b8f251182019c44c882320161a844c2406783d6019c105825504a608b424d80b70ece2b120d4c3a10ca20f1477b91ab06c2226c44c88970d4608441a787bb106e1f5c3a88345128e072c792412180a6)) (q (ReplayFast.packedGroup 6 0x372a006c1b100e5001e00680071bde00246ae80031a7a042c0a58051226e114422b8de91bca151c933947d0a3637dc2d18ea8801b001c07b8dee800f001c6ba8003001235740c1802f001a372c1fe8de3034a345c04d8d3d0296063c1a488a4801b11c400380031aea00246ae8183012234f2003d30f001251f4017819d1bc600246ae80031a7a491c19b8dcb01760fe2001c013000600340038de50a463ebc2c789d4800f00346f78003001600440048d5d029a01440038df302ce147c2a3856b1bee37a42d18497081a0052006c0030a6e002c00880091aba05340288103003a37940218007001a37cc0b385470ad6016c6f481fd10321d3c24787850c022aa200ec003002600442918527131237cc6fb85990b422752006c459089e37cc2a38de88007000c6f981670a46147c6f28df7001a168c6f7801d08b6113c6fc881d1bd100760018df302ce004428f8df7001a168c6f7810308e2016c0fe85231bca010c00580091aba0534028875d00e21dcc402801d091e02cc20d8de9081643a200ec0031be6147c6fb800d0b4637bc238800b002200246ae92a10c02347468b80af1ae90036009804e8007004c00580110ab6001c6f285271bee01a42d0800d13aa000c2ce845d131237ba009c011001235740c1947d061635d2001c0091aba2754001859d0a7a3ff46f4400d800e3794008801d001a004c6fc400d841e082c1028dad1b0e365c134800c8027001c6f2801d0a4e37dc2d08011001211bc4a6947d009d001e2ad800b002200246ae814d08b2004c6d68101000e00b46e58165006608dc0a18de91f5e14f42068c75237e35d424790f4806737e410582051b0e02e46cb402d802208241018d871b2e09a474e401381ea001c106802d1b95001e2ad8011001235740a6805124ca1e2c00985a11f5e37dc9808d75000e04440c1846524f637a2009c0091aba05340289265105a11640218013011e37a40c086f128f900b610782070402361c05b8d96802300246ae814d00a2337407780110a3e149c6f98de508b201cc7d7802d1aea04440c18095006600d400084071b96059401f8de924f61e1c3c589a924ca0b4c05a403f80024c6426c8465007e083c1008df90b9e365a01fc0091aba05340288141091e2cc428740358066004428f80731f5e37cc2938de508b2337407780091aba05340288105006a14f46f484d908ca1d7c22181510a1e37e42058dcb091e08444d94035806633740168d75012a00246ae818302220b7c3c3876302da0da40eb403399ba00b46ba80091aba004428f8df30a4e379422c80ef029a014429b82df0f161e3c932882103fa159c1ac921f1b9500b62b980119bee00446fb800902ce148c6f280730b4637bc238802d0302029ca3e402d9bee168c6f78cdd093a00246ae802d1aea044404a90e50bf100b69878d17259e1da43ff80b3171237a200ac457083626cc3c981fd1036016c280810105b20002008cdf30b4201ca005c0ef01963372004c00b00122ca46f1816107fe48546d6400981d600bc0d8800b01d200446f48009291235d429d8015006a345c016815301c500b60db87991ec200fa00ac00b001252246ba853b1652378c0748df302b606dc3cc8f61002a345c04d878308824a341428dad1b2e08848d0941a802b06840174009802237a400580e91b9605640168df3017e00cc27381a124ce1c3c87193491bca37bc66e801500c20022019c0111bd200b46f980bf001603a401984e3002900b66e58159002237a400580e9223635d401681b70f323d8401a8d17007f430c2649490806b119c0d09275006a3a9a016d11b1aea119c0058181030a3a9c03d8d168023004406b8011223635d40168d3d021a03a4754402d8016138a008c00b09c637cc2298055001603a469e8015291235d429d91bb0612004200acd3d002a37ca00ecdcb041201fa00ac03f1b96101c6d6815b002a372c10182091b2e361c0de8eab101d002e07485370a96154c6f98de902b60154229801d1a7a00fc0168dcb0096002c66e8075053a15944148355244501fe0608d8680eb37cc229805502b63ebc2d08df715ee01fc03a8d17091e12b49678de50ed21ffc05940759b9634f401f8df30d1a37e459282112109002e0168dcb003a34f42a58df30aa637a4229853701d2002c7d785a11bee12cc9808d75021a101c6d6868d164a055a005cdcb1a7a37cc229815b0a6e002a025c0eb005b058400e8d3d0a9637cc2a98de908a601540ad853701d200b40c08197034635d46f182a7021a0ffc7d78dad010201d46f28df90096178c2f98156805b152c0678faf1fb635d401781851fb2345c01692ba819f04743688010803b152c6f985531bd214dc079801d19ba03f408e852b0a5237946fb840d093a033a07ec55501d214dc2a58df30aa637a422980f30302068c1538de31f5e16846fb83ff0a5236b412e810502a20c648eb401d8aaa03a429b854b1be6154c6f4845322f606040d182a71bc63ebc2d08df70a52070400e40e981ee03bc0748def19ba479468b40f382be045409f80eb8346203a071c4e31a7902fe22e80bf21ee37ba065c0f701ea03a46f78dad1a2e4a84270864d094e098418882a1240503066e58203041a08446cb8dad1bf22b84135830102560cb205fc45308b237a42088de4816f06f46fc821903be0a5c17140b3881a) (ReplayFast.packedGroup 6 0x251429592d7079a09dc0fc89ff148200a416387cd051a03346cf88d31ea102567868ac9165e108c50089810da215647568663068602ac4d183b307dd023e59784230c8a001c786816b0902160c281867f06f6167c1c382270156009417f8981012614c4368806500fa125431f810681032cbc21186451e1a120404085030cfe0dec2cf83870156009417f89810e8d020659784230c8a3c3456480ad260a4b7c01280850102023c049c5490549023e0a4808f0123046c739408f82920d943364081829219142cf84d520fe05540558b01128a270a03fc6ef068500c601887eb01a5018e0c4824f0001003e003800f00c646440408007232200841d08aa680c7003c0038063072201cc0108a93154e3e4c446888b106e20cc55285f11ff64fec53e400f800e2a8400785930b1600bc53b86df00fe0e440478a4901222a3454f863f005e2a843639329146902462c18593005e162c2408649130e0f540d389fe811f2a84786816b201101fe003919100fe02063a4800880ff0e8454f400f800e2a8409c8a6900fe163c0178063153e18fc0e68a4900462a748ae92dd151a0e441d1807d001e228c54a407f9e1a001c2cf817914922a8409c8063153e264c51a40638e9646d2003c58d00e601fc03e80070d9a018c040825f14ee097c0498a9e810316442c1858d00e601fc03e80070d7e1b34031808f1e1a02040be8090812738fc4458833153a157c4378a34811f105c2128ffd1fee023c44680931c86211441c8e3f14f62a645368aa30c222a7a049ca73151e299454689491515023e20b8f7510a2390c0478a7281233c342409127010624ac96d408180c6001c36685830b1a01fc03e80730b223c340b5806513460ecc0eb822b05ea0dcc3f38f7510a2023c0409126811f105c2128ffd1c863fdc5328a8d0f02220c5454063800e1b3435f807f00fa3c340b58b2f018e105c2118227015601944d182f506e61f9c79b8f751122390c2d78a90800f160c03f85951e1a018c3228b2f060a199406384230156268c1d982ff084214c4398800680c7160c03f808f0b1a1654017859100c614c44928a05136a0242031c08f0b1a165401785911e1a46bc031852d1fca3ff4048408f8b1a01cc2c88f0d0cea097c298852d1fca3a447fe8ff70d4e24ac3c08aaa810324ac1f7407f8da2160c2c68f0d00fe14b429a82c125be2fba03fc5830b1a020478685951df600bc2c884251ffa023c5da80970a460ca4048830500fd024651a8a6914ee2a347fb92ff026a2a542da8d62811f16342c88ffd084a3c342ca8efb0da201cc01785310256023c51a8a77153a2a347fb92ff026a157c54a85b51ad5023e322866500b210b2040cf0d0b2a160c2c68efb0da201cc01785910cea097c2968fe5082e3ff40408a791fee4bfc5358a37152e1e0409a8d628103097c33a8ff725fe2afc21d8781010229cc5328a8b0abe4e5a040c86b108e157c27b8a6080ff0ec402c83b480a7014c762915280fb017c028c0730362014203dc3dd005d017e511803f809e289c561805f142a007c510803f144a285c0278a2722ba244c2c286431c620e4444f875507520c344f18a1101f640b44ff407580e6163c0c8405f80e6288c0278a2700be2b0a038c6491d6a4644038874b075a0e244ff40719e1a46440b5839106e1017e0d89157005d00fe50b807100be286403a858f00f612041e689ff005e01cc0278a271446457444b8751113220cc44d88150f861b0436a8f0d007e287450f90150b4214fc14d407b809e2b5c5134075944628540278a27142e1714039405f942e01cc02f8a15028e288a02fc05f00ea18e450e4075809e289c50b85370cba51ec2cf9157018501c65108a17009e289c0398a1d144601b68ae8ecf1ff501863828749075e030c004403f93fe1974392816b142202641ed81e902f200bc44a803f00e6168c307405f8d82288a028c593005d009e02886d10e36190c38f83a70d9e444402f83ed004e130c2c9801e80bf014488886d10e36190c02a83e70e3e1b3c039917902e601cc03e91f880ab0ba402a8000804f296c52c89e9004e297a02ac9ff01b603b2028c71f22221b3c1d386d10e36190c0278055098600640c8859900a1015626180190322014411d81731e56000402f80da80a30064286801f07a22c6a027c5950097064403940438766002a01fc0cd1d7100561bb801480771b1401d40358d8639ea019c247089500c6229806c805b18b42e5401d86a20fda00ac38502dd004e131843e802328a450883991471002e4d180098016001c0398faf003a37a423280130022345c03980071be600246ae80031a7a042c0288c9528fa00542d0914d248e14dc2ae8df70ef21dfc7fe8443287a2b447b0876b10023794205834d19ba4aac20d841f0126124c07380b50c761fcc816401d8022001c6f980091aba14f400ac0031a7a00246ae947d1371004e0088009000e37cc6ae84d91bd214f42648d17000634f4009947d0869004e0038df308a613646f4401180e6001c0088de91f5e001c6f980091aba14f49878d75000634f400480131ab900460398007000634f40048d5d00223ebc9878d750027060c4dc401189ce001c6f980091aba000c69e810b029614dc9338de5024a1dfc4008faf01fe119496180310a1d001e00380031a7a00246ae800d1372491c29b834d1296))) (q (q (ReplayFast.packedGroup 6 0x740708fcb12b629ac47b88fb13fe184c119823110f23e845738431067e0b8454b80c9117e1234245806f0ee600e4084801a807b1b7c1df872b113220cc4118391014a1eec3928181007e00f4535818713ed00f61ba803c807f1b7c39588971c920da41b6822b16bd00f60d981b50d5a1a8c2a185410df200fc2038041007a094c456403f8d460bec76e86f9026e02c43c540318026011c1b4872500ae00c400e803f28aa000c0034031808e01d400983690e2e1c9402b8a6b14b6018c03840138026013403e801d0096190c18689ff008e3c5444f87550b0a45dc8c789f7072203ec8168a368027190c33a8073008e012c02b806900ba28fc51e8a4b0cba11e4278915d113651548c7881513ce0e44573803122ba227c3aa88991066197446488c52262157c21581b5036628a41a885b900261a7416986c3200501a6031805d80ae017452540638b0e44440014047809e018c0238a5e80c7013c02b8585003e2a843218aa5003a13ac01f405d803a00fa015c02b1539016e5378a9b086629f202cc8cd15620ef404e40278e96009c03e40578b2607c2012c025276600a201bc6c91ef2296a019c7e914650076027804b006605e403983570d8a10044b083910e260ea42c7874b061a27fc012801d0cbe500c4058ab8803b27ec53e8a3b0abe0072019c073215a161402585930d9a022c51f915d113220cc71d80318b1e1c5a005c3ad001500b61f684dc8057007c52d4015805600b2009c3c506a22ae2007c3970d821c0c306886d24fd00063688013002a04b42988001001e2974726401585fa00040078699017a0234042801512a1004e17e8001001e1a6418d801302ce005404292b7001e2bda00ac05b01f22b8a009c2fd0002003c34c8951256e0cb2007c01505fa1b441388013001e00540b382fd00c6000436882c1160225f449f862504ba3a8c21790351dea1cec2cf4013802a0bf4031838d256e004a00ac001002a05cc0244015801e0bf4031801503ce13ba00ac2fd1c8e0bf4009c06b0655003e17e832d00c6003c9b8838d047e4dda007c6d1001e15cc298400f85fa0cb403192b680030bf400086830d0e0054209838c8003003c00484050001003e007801308021d1a007c01300ee003c03482fd2135004e18b873b062e01642ca817f05fa1ba40078ea3208618b400a80ab0e6252542c8931928321054042898d09dd003e17e86d107f6163c007861f05fa004c1c68ea3121e01e2007c01305ba0bf41c68ea3121e0fc4133930f001e01b402e84ee8027163c11f83f10026163c8218f1d047e015c310918f005e1d1c476401585fa0414031897c80270bf436880890106004c03f862d1f621bb4019813d006213bc4be9495264e00dc0b2808f002900de11c803680630bf43688fb10dda08fc11c862d02e20244195803101010246376862d0106022436890bb26ea0206a4a9327011d00ce17e86d100fe3ec4376823f0472004c04180890102410c01990bb26ea525499382fd0da23ec431680ab011f154420a403380fe08fc17e8239002600cc1954081a02e01fe17e838d02f2212417e838d011213bc02e8669261e0af42bb82dc80bb0bf41c686d1037a39a437681dd05ca0172009c08305fa1b4433f868f0d0a004c0b283310b1601fc751838d070e456c9af80dd01e101fe044823900fd004e04482fd0656004c2c5871880271a1433f80130d1e1b443a387230976129403fc24103b901de17e860705fa1b4413887ae80db085c109832a80c70884386404382ce01a201bc2fd06560f84019caf7006304148c6402d87620022014c4fd078a074a012c9ff0c9e0f0451d4023800627e42be89e8801f186c2db40078496297a001c04b00063c340b5859502f227ec4f3800713ea2cbc211807708ee27fc43d89e4800f000c2ca89fb0b2627ac03989f100da27da001cf0d0b06001c0078025236a008c001858f02f20ec403440038b062cbc03980250046000c25781728007160c5648007004a00b4017864509023c344448029022e45ec476826d0cd21a0c031800306f20fca014c583004a008c8da85310da20ed40198008804719142408f0d0b0600940168889165e001c88d8029005e167c0498023023e10b433483f311d900b6050937880532cbc7868523004a46d42128423000e12042c7899b02f205dc0cd807708ee00a401681c5038601fc152402d93fe010c04b824505ba0362014cf0d0b06163c018402580e62cbc2128423000e3c342c18025005e164c2c7899b033601dc7fe847713fe00a401680318afe2b22016c52109020dec34481c3038e142c12e40298c8a12040148ac9084e174c0e181bf0b5200c401685a1052a363a018c5a1049900b62d0828b1a1100a625f9305006e2c0c148819f0f99009659784230c8a001c78685830302023c56480ad09c24b7c012808501060204014802d0122045c8bd852b25ae09dc98b80308123160c7868645165e108c0c08ac9015a4b7c0128081005a162c039808301220252016d30509c2167c01684d48103024c16040299e1a160c0c0808f15924c142708645015a2cbc21180070052162c18e802d80d202ac016894501a20bac1d940299e1a160c0c0808f15924b7c0418007010201cc2cf80910b063c34564930516064b7c0728083010a2cbc21181810c8a02b401284e10cea12042478095022e) (ReplayFast.packedGroup 5 0xe5c0278023154a001c4ff822f0cbe1fa451b4007809e008c0088aa500ae00340078015005a0e240198a5b09a6001a006c1950c6600441cb800d002e0efc0e880530afa296a00bca5f00be007c840888b152620cc2c581d70be22a92006c011002e27fc00680670051005e3198397008a241c48580168053004400a8675008e0184006837d006a2ba436880290072016c6fd85830cb500e6051816b1e1900d64cd802e801f00340088a9d001e28d2011c01500220e5c02b8375005228ec0e884c3000e012c019802313fd00ce323823508d202044b9836f01a9001e02b83eb046a021423480810392001c2ee85ab1465005602780570029003e1a88539001d008e1cb822f09ae197c31c8032802301cc02583d30072292c0088a3f0046171451e4011949600e40118a3d207222147198a4b0e4a422401a81d70022292c2af86d500721b0481c888b10661a6a01ac59900b1004651e80110005008e0018a4b002300e403788970ea200d436a806f00460e44008806b00ca00e406f8a45114641345234023912e1d4401c86c129060e44011804301be01f2037c06f22de2922037d15d147e1c941c485930b160f7c0b140438072008c319807d10b2291201acf931489004652480390d82075c240855f0daa1c941c880030b060e2452289ff0cbe3b5c44c88330df200d41a38a470cc60d0c021807d10de0042021c0df06560cb413a81d90086053c89940238612008a007d3f30db61b041cb83b905f24eec9d8800f0faa1fbc30b833d0812044c16581b50b4208043c693210f9101260ca8048801300740378008810b19a4323823512e60a0c0dc4083a0160e841648f88810325ac00a407f8daa222c44c900724fd01e617993ac80ef015c00440718032078c552406d8056296453b814714d1008e036839f00710086010803e8017002c011406f8016265a008c00b002101b6005856880d7002c062406980161252031c00b1e21017e005858080bb002c47f405780161d1a026c00b0e99011e00587488083002c551403f801627e201ec00b147100e60058a4c8063002c536402b80162a7a013c00b120500660058aa6800f002c00c84950afa001a00ec00b0769006e1d28000802b002c00a40138ac64f4a005c013008e1c943a581190026011c392805700161614013801d0055002e00980470e4a1d2c025858709023d9c2bc81790015004e0188643231e0e440098047077e01cc1b4872500ae01d438b854500361cac052855f1132205453587d70cba061c57389f70a7a515402f907d146d006e0188643231e0e440098047077e01cc02580570dbe1cac0528897102a392401e945500be)) (q (ReplayFast.packedGroup 4 0x441af80fb19023214039801300e20482009c1b50366060403e82290cba1c9c44c88970fae20cc3a88029007a0174020802705e625bc7c188670d8a15c41a5886f02260814009402980fa005c007870b0b4238e48ab80368037003c01840038036000a000c0010005008e33a8054803f19d402640178d821b24511400d8fae1f3c370907d21fe01e2005c00b00e50016007807e800701cc00380170302001454e802300062a3453b82390c9a01242cf8aa1090e003454a4017800a160c0038eb1005d001600b801f00e600140158a9d0d8228d45508a590afa01ec827401f80e6164454e802300d9005e2c9859500522a72002c02b04a2007c0158639153a1b040118a3516ee157c0028017207a2bd2002cf0d005618e454e8a3502f216545a6800515e9005e011802b0c722ddc51a8ad3026a3c3477d80a90b220e0400b8b6f161a0f640668cf10e7233d2014c02b14b22a8403985c514d1008e2c78aee803f00ac31c8b7a802f066c7e44015807e003e003800f073e01f4008d4570095003e0038391001e0574025400f80c60e84003839f00fa01244fd857b062e1b4c00783a113ee202c36081aa801f0e8400181fb000e0e7c03e839701be01244fd86d113ca41341e289f31dde27da006c6c30bc2021a003c00702ea01a4003c0730022) (q (ReplayFast.packedGroup 3 0x1b1c5474009800601d4003872500ae002417e868127ea27fc32f91710003004c1c880008007012c00680070092000c3608aa48007001c0098049001e000c4fd8a3b05fa05e49fa802513fe2cac041400f8022013c00e800f00ed004e003801f0096004c1f080050045004e0038049003e004c00d89ff0046404c00b401b8036012c9fa80068037001c00f82fd0011005e03e809f035d004e0278019004200460028006801b013c02b4009800e0024002c051009600142ca8056800b012c024801100e6004c03e8a2d0062235400d8a6f14d60f1400b8005036606d4006903d0f9e20cc3bf8563007610f44b640138092) (ReplayFast.packedGroup 2 0x96001c001803d0006013c00c800505fa4fd44ff8011007e3c5444f87550592010402b80010b710016008801d00fa00144ff817927690016001804f0032004401f81990079000e025800700060014004800b002a27dc2c9855713d5002631f80090d82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30849 : (runProg 6 (evenMask 217) (s30849,get4 s30849 0) p30849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h91 h96 h106 h109 h111 h112 h114 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s30849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R Z4775 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1617 32),Z6190,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2715 u114 114),Z7785,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z167 68),Z3866,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1127,Z1127⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6529 u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,Z2894⟩,⟨⟨(R u68 Z372 68),(R (R Z4042 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z5251 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,Z6966,Z2056,Z2056⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z705,(R Z4362 u91 91),Z705,Z705⟩,⟨Z1484,(R Z5845 u112 112),Z1484,Z1484⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7511 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z4795 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1738 u42 42),Z6266,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2741 117),(R Z7839 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3950 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,(R (R Z4900 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1947,Z6610,Z1947,Z1947⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z436 u105 105),Z4154,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1326,(R Z5366 u112 112),Z1326,Z1326⟩,⟨(R u106 Z2176 106),(R Z7021 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u111 Z749 111),Z4552,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 Z1515 32),Z5966,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u16 Z2467 16),Z7637,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4817 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1808,(R Z6398 u64 64),Z1808,Z1808⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,(R Z5006 u114 114),Z1180,Z1180⟩,⟨Z1973,(R Z6686 u64 64),Z1973,Z1973⟩,(R u57 Z2947 57)⟩,⟨⟨Z541,Z4234,Z541,Z541⟩,⟨Z1365,(R (R Z5507 u91 91) u124 124),Z1365,Z1365⟩,⟨(R Z2210 u47 47),Z7161,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3292⟩,⟨⟨(R u65 Z845 65),Z4708,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1558 32),Z6038,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2623,Z7678,Z2623,Z2623⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1105,(R (R Z4850 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u4 Z1838 4),Z6466,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2822 53)⟩,⟨⟨Z332,(R (R (R Z4022 u14 14) u78 78) u112 112),Z332,Z332⟩,⟨Z1212,Z5076,Z1212,Z1212⟩,⟨Z2013,(R Z6862 u64 64),Z2013,Z2013⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z580 68),Z4294,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5694 u114 114),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2249,(R Z7264 u64 64),Z2249,Z2249⟩,Z3357⟩,⟨⟨(R Z915 u114 114),(R (R Z4750 u14 14) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1593,Z6114,Z1593,Z1593⟩,⟨Z2668,Z7737,Z2668,Z2668⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R (R Z4780 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6206,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z7793 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3875,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1131,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1131,Z1131⟩,⟨(R u117 Z1913 117),Z6534,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2902⟩,⟨⟨Z387,(R (R Z4046 u14 14) u78 78),Z387,Z387⟩,⟨Z1288,(R Z5294 u112 112),Z1288,Z1288⟩,⟨Z2068,Z6977,Z2068,Z2068⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z710 16),(R Z4398 u114 114),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R Z1496 u125 125),(R (R Z5854 u114 114) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u106 Z2391 106),Z7534,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,Z6286,Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z7851 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3975 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R Z4914 u112 112),Z1163,Z1163⟩,⟨Z1957,Z6630,Z1957,Z1957⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4170,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1335,(R Z5401 u112 112),Z1335,Z1335⟩,⟨(R u106 Z2181 106),Z7027,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z4652 u112 112) u114 114),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1535,Z5986,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7647,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3778,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1084,(R (R Z4822 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1816,Z6414,Z1816,Z1816⟩,(R u117 Z2787 117)⟩,⟨⟨Z281,(R (R Z3995 u14 14) u78 78),Z281,Z281⟩,⟨(R u32 Z1184 32),(R (R Z5036 u112 112) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,(R u57 Z2953 57)⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨(R u32 Z1395 32),(R Z5570 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2221 111),Z7179,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z864,(R (R Z4735 u14 14) u78 78),Z864,Z864⟩,⟨(R u32 Z1562 32),Z6058,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2646,Z7691,Z2646,Z2646⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R (R Z4855 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u68 Z1854 68),Z6486,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z4027 u14 14) u78 78) u114 114),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R Z1230 u96 96),Z5084,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2022,(R Z6883 u64 64),Z2022,Z2022⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z592 68),(R Z4302 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R (R Z5732 u112 112) u114 114),Z1447,Z1447⟩,⟨(R Z2268 u42 42),(R Z7282 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3375⟩,⟨⟨Z935,(R (R Z4756 u14 14) u78 78),Z935,Z935⟩,⟨(R (R Z1600 u91 91) u96 96),Z6130,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2674,(R Z7753 u64 64),Z2674,Z2674⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),Z6226,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),Z7821,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3879,Z175,Z175⟩,⟨Z1137,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1137,Z1137⟩,⟨Z1928,Z6562,Z1928,Z1928⟩,Z2906⟩,⟨⟨(R u1 Z398 1),Z4118,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R Z5311 u124 124),Z1305,Z1305⟩,⟨Z2079,Z6983,Z2079,Z2079⟩,Z3198⟩,⟨⟨Z717,(R Z4490 u114 114),Z717,Z717⟩,⟨Z1500,(R (R Z5860 u114 114) u124 124),Z1500,Z1500⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7574,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1776,Z6358,Z1776,Z1776⟩,(R u53 Z2754 53)⟩,⟨⟨Z228,(R (R Z3980 u14 14) u78 78),Z228,Z228⟩,⟨Z1167,(R Z4952 u91 91),Z1167,Z1167⟩,⟨Z1964,(R Z6650 u64 64),Z1964,Z1964⟩,(R u121 Z2930 121)⟩,⟨⟨Z493,Z4186,Z493,Z493⟩,⟨Z1339,Z5417,Z1339,Z1339⟩,⟨(R u106 (R Z2185 u105 105) 106),Z7048,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4681 u114 114) u124 124),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6002,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7656,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R Z4838 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2808 53)⟩,⟨⟨Z303,(R (R Z4004 u14 14) u78 78),Z303,Z303⟩,⟨(R u32 Z1191 32),(R Z5042 u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2001 u47 47),Z6795,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u4 Z555 4),Z4266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1401 32),(R Z5585 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u111 Z2232 111),Z7238,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3331⟩,⟨⟨Z887,(R (R Z4740 u14 14) u78 78),Z887,Z887⟩,⟨Z1566,Z6074,Z1566,Z1566⟩,⟨Z2658,(R Z7704 u64 64),Z2658,Z2658⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3841,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1118,Z1118⟩,⟨(R u68 Z1862 68),Z6494,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z346 4),(R (R Z4034 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R Z5176 u112 112),Z1235,Z1235⟩,⟨Z2032,Z6908,Z2032,Z2032⟩,Z3066⟩,⟨⟨Z637,(R Z4314 u91 91),Z637,Z637⟩,⟨Z1471,(R Z5751 u124 124),Z1471,Z1471⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z7342 u64 64),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3384⟩,⟨⟨Z956,(R (R (R Z4762 u14 14) u78 78) u114 114),Z956,Z956⟩,⟨(R (R Z1604 u91 91) u96 96),Z6146,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2680,Z7759,Z2680,Z2680⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R (R Z4790 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1713,Z6246,Z1713,Z1713⟩,⟨(R u53 Z2736 53),(R Z7832 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3883,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1153,(R (R Z4896 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1937,Z6578,Z1937,Z1937⟩,Z2910⟩,⟨⟨(R u65 Z421 65),(R Z4130 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R Z5337 u124 124),Z1317,Z1317⟩,⟨(R u57 Z2097 57),Z7005,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3204⟩,⟨⟨Z745,(R Z4530 u114 114),Z745,Z745⟩,⟨Z1507,Z5923,Z1507,Z1507⟩,⟨(R u111 Z2445 111),Z7601,(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,(R u53 Z2758 53)⟩,⟨⟨(R Z254 u14 14),(R (R Z3986 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1176,Z4991,Z1176,Z1176⟩,⟨Z1969,(R Z6669 u64 64),Z1969,Z1969⟩,(R u121 Z2938 121)⟩,⟨⟨Z515,Z4198,Z515,Z515⟩,⟨Z1349,(R (R Z5493 u91 91) u112 112),Z1349,Z1349⟩,⟨Z2193,Z7112,Z2193,Z2193⟩,(R u111 Z3247 111)⟩,⟨⟨Z811,(R Z4690 u114 114),Z811,Z811⟩,⟨(R u32 Z1554 32),Z6022,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z7673,Z2581,Z2581⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3800,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R Z4845 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u4 Z1833 4),Z6450,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2818 53)⟩,⟨⟨Z327,(R (R Z4013 u14 14) u78 78),Z327,Z327⟩,⟨(R u32 Z1200 32),(R Z5048 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2008 111),Z6829,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4285 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1412 32),Z5662,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2239 u105 105),(R Z7247 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3351⟩,⟨⟨Z901,(R (R Z4746 u14 14) u78 78),Z901,Z901⟩,⟨Z1570,Z6094,Z1570,Z1570⟩,⟨Z2662,(R Z7726 u64 64),Z2662,Z2662⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3860,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1123,Z1123⟩,⟨(R u53 Z1874 53),Z6510,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R Z5215 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z6923,Z2044,Z2044⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z641 109),(R (R Z4346 u91 91) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1476,(R (R Z5838 u112 112) u114 114),Z1476,Z1476⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7387 u64 64),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3412⟩,⟨⟨(R Z968 u91 91),(R (R Z4766 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z6166 u64 64),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2698,(R Z7768 u64 64),Z2698,Z2698⟩,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6194,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7786 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z168 68),Z3868,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1128,Z1128⟩,⟨(R u117 Z1907 117),(R Z6530 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2895⟩,⟨⟨(R u68 Z373 68),(R (R Z4043 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z5261 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,Z6967,Z2059,Z2059⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u16 Z706 16),(R Z4368 u91 91),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1485,(R Z5846 u112 112),Z1485,Z1485⟩,⟨(R u109 (R u106 Z2379 106) 109),Z7516,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1743 106),Z6270,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2742 117),(R Z7842 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3954,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1160,Z1160⟩,⟨Z1948,Z6614,Z1948,Z1948⟩,(R u57 Z2918 57)⟩,⟨⟨Z440,(R Z4161 u112 112),Z440,Z440⟩,⟨Z1328,Z5368,Z1328,Z1328⟩,⟨(R u106 Z2177 106),Z7022,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u111 Z750 111),Z4620,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1518,Z5974,Z1518,Z1518⟩,⟨(R u16 Z2469 16),Z7639,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1813,Z6402,Z1813,Z1813⟩,(R u117 Z2781 117)⟩,⟨⟨Z277,(R (R (R Z3992 u14 14) u78 78) u91 91),Z277,Z277⟩,⟨Z1181,(R Z5009 u124 124),Z1181,Z1181⟩,⟨Z1974,Z6694,Z1974,Z1974⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z543 u91 91),Z4236,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1366,Z5541,Z1366,Z1366⟩,⟨(R Z2212 u47 47),(R Z7162 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u65 Z849 65),(R Z4722 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1559 32),Z6046,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2634,(R Z7681 u64 64),Z2634,Z2634⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1108,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1108,Z1108⟩,⟨(R u68 Z1848 68),Z6470,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2833 117)⟩,⟨⟨Z333,(R (R (R Z4023 u14 14) u78 78) u112 112),Z333,Z333⟩,⟨Z1221,Z5077,Z1221,Z1221⟩,⟨(R u111 Z2014 111),(R Z6868 u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z581 68),Z4296,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5695 u114 114) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2259,Z7276,Z2259,Z2259⟩,Z3359⟩,⟨⟨(R Z916 u114 114),(R (R Z4752 u14 14) u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1594,Z6118,Z1594,Z1594⟩,⟨Z2670,(R Z7740 u64 64),Z2670,Z2670⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1659,Z6210,Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R Z7807 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3876,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1134,Z1134⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6538,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z2903⟩,⟨⟨(R u1 Z389 1),(R (R Z4047 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5297 u112 112),Z1299,Z1299⟩,⟨Z2072,Z6978,Z2072,Z2072⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z711 16),Z4406,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1497 u125 125),(R Z5855 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7555,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1770,(R Z6290 u64 64),Z1770,Z1770⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z3976 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,Z4920,Z1164,Z1164⟩,⟨Z1959,Z6634,Z1959,Z1959⟩,(R u57 Z2927 57)⟩,⟨⟨(R u106 Z476 106),Z4173,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1336,(R Z5407 u114 114),Z1336,Z1336⟩,⟨(R u106 Z2182 106),(R Z7030 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u16 Z765 16),(R Z4674 u114 114),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1544,Z5990,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7648,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3780,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1087,Z1087⟩,⟨Z1817,Z6418,Z1817,Z1817⟩,(R u117 Z2788 117)⟩,⟨⟨Z289,(R (R Z3996 u14 14) u78 78),Z289,Z289⟩,⟨Z1186,(R Z5038 u112 112),Z1186,Z1186⟩,⟨Z1981,(R Z6730 u64 64),Z1981,Z1981⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z548 4),Z4252,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,(R Z5571 u112 112),Z1398,Z1398⟩,⟨(R u111 Z2222 111),(R Z7187 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z877,(R (R (R Z4736 u14 14) u78 78) u91 91),Z877,Z877⟩,⟨(R u32 Z1563 32),Z6062,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2647,(R Z7696 u64 64),Z2647,Z2647⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3831,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1115,Z1115⟩,⟨(R u68 Z1857 68),(R Z6489 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),Z5087,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2023 111),(R Z6900 u64 64),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 Z3037 121)⟩,⟨⟨Z599,(R Z4303 u124 124),Z599,Z599⟩,⟨Z1450,(R Z5736 u112 112),Z1450,Z1450⟩,⟨(R u106 Z2270 106),Z7285,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3376⟩,⟨⟨Z938,(R (R Z4757 u14 14) u78 78),Z938,Z938⟩,⟨(R (R Z1601 u91 91) u96 96),Z6134,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2675,Z7754,Z2675,Z2675⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3683,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z4785 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1698 65),(R Z6230 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z7822 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3880,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1143,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1143,Z1143⟩,⟨Z1931,(R Z6566 u64 64),Z1931,Z1931⟩,Z2907⟩,⟨⟨(R u1 Z402 1),Z4122,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1310,(R Z5322 u91 91),Z1310,Z1310⟩,⟨(R Z2080 u112 112),(R Z6991 u64 64),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3199⟩,⟨⟨Z742,Z4498,Z742,Z742⟩,⟨(R u32 Z1501 32),(R (R Z5861 u114 114) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 (R u109 Z2442 109) 111),(R Z7577 u64 64),(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1782,Z6362,Z1782,Z1782⟩,(R u53 Z2755 53)⟩,⟨⟨Z244,(R (R Z3982 u14 14) u78 78),Z244,Z244⟩,⟨Z1172,(R Z4965 u91 91),Z1172,Z1172⟩,⟨Z1965,Z6654,Z1965,Z1965⟩,(R u121 Z2932 121)⟩,⟨⟨Z505,Z4188,Z505,Z505⟩,⟨Z1340,(R Z5430 u91 91),Z1340,Z1340⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7052 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3244⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4682 u114 114) u124 124),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R Z1551 u78 78),Z6006,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1097,Z1097⟩,⟨(R u4 Z1827 4),Z6434,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2809 53)⟩,⟨⟨Z304,(R (R Z4005 u14 14) u78 78),Z304,Z304⟩,⟨(R u32 Z1193 32),(R Z5043 u114 114),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2003 u47 47),(R Z6805 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2999⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4270,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1404,Z5586,Z1404,Z1404⟩,⟨(R u111 Z2233 111),Z7239,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3337⟩,⟨⟨Z888,(R (R Z4742 u14 14) u78 78),Z888,Z888⟩,⟨Z1567,Z6078,Z1567,Z1567⟩,⟨Z2659,(R Z7711 u64 64),Z2659,Z2659⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1119,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1119,Z1119⟩,⟨(R u68 Z1863 68),Z6498,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u4 Z347 4),(R (R Z4035 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),(R Z5191 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z6910,Z2033,Z2033⟩,Z3072⟩,⟨⟨(R u109 Z638 109),(R Z4322 u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1472,(R Z5800 u112 112),Z1472,Z1472⟩,⟨(R u111 (R u109 Z2325 109) 111),Z7343,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3385⟩,⟨⟨(R Z964 u91 91),(R (R Z4763 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1605 u91 91),Z6150,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2681,(R Z7762 u64 64),Z2681,Z2681⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1734 u42 42),Z6250,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2737 117),Z7835,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1155,(R (R Z4897 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1939,Z6594,Z1939,Z1939⟩,Z2911⟩,⟨⟨(R u65 Z424 65),Z4134,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,Z5339,Z1319,Z1319⟩,⟨(R u106 Z2173 106),(R Z7008 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u111 Z746 111),Z4538,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1509,Z5954,Z1509,Z1509⟩,⟨(R u111 Z2446 111),(R Z7604 u64 64),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3470⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u117 Z1059 117),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,Z6382,Z1790,Z1790⟩,(R u53 Z2760 53)⟩,⟨⟨Z257,(R (R Z3987 u14 14) u78 78),Z257,Z257⟩,⟨Z1177,(R Z4995 u112 112),Z1177,Z1177⟩,⟨Z1970,(R Z6670 u64 64),Z1970,Z1970⟩,(R u121 Z2943 121)⟩,⟨⟨Z517,Z4206,Z517,Z517⟩,⟨Z1358,(R (R Z5494 u91 91) u114 114),Z1358,Z1358⟩,⟨Z2197,(R Z7117 u64 64),Z2197,Z2197⟩,(R u111 Z3256 111)⟩,⟨⟨(R u1 Z814 1),(R Z4697 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1555 32),(R Z6026 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,Z7674,Z2582,Z2582⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1102,Z1102⟩,⟨(R u4 Z1834 4),Z6454,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2819 53)⟩,⟨⟨Z328,(R (R Z4015 u14 14) u78 78),Z328,Z328⟩,⟨Z1205,Z5057,Z1205,Z1205⟩,⟨Z2010,Z6844,Z2010,Z2010⟩,(R u57 Z3003 57)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4287 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1418,(R (R Z5687 u112 112) u114 114),Z1418,Z1418⟩,⟨Z2242,Z7248,Z2242,Z2242⟩,Z3352⟩,⟨⟨Z911,(R (R Z4747 u14 14) u78 78),Z911,Z911⟩,⟨Z1571,(R Z6098 u64 64),Z1571,Z1571⟩,⟨Z2665,Z7734,Z2665,Z2665⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,(R (R Z4874 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u53 Z1883 53),Z6514,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R Z5221 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,(R Z6931 u64 64),Z2052,Z2052⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 Z644 109),(R Z4350 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1478,(R (R Z5839 u112 112) u114 114),Z1478,Z1478⟩,⟨Z2348,(R Z7394 u64 64),Z2348,Z2348⟩,Z3413⟩,⟨⟨(R Z969 u91 91),(R (R Z4767 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1611 32),Z6170,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2699,(R Z7781 u64 64),Z2699,Z2699⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6198,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R Z2717 u124 124),Z7787,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z169 68),Z3873,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),Z1129,Z1129⟩,⟨(R u117 Z1909 117),(R Z6531 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2899⟩,⟨⟨(R u68 Z379 68),(R (R Z4044 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z5282 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,(R Z6970 u64 64),Z2062,Z2062⟩,Z3158⟩,⟨⟨(R u16 Z707 16),Z4374,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1487,(R (R Z5851 u112 112) u124 124),Z1487,Z1487⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7521 u64 64),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z4797 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z1749 106),Z6274,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2744 117),Z7844,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3963 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1161,Z1161⟩,⟨Z1952,Z6622,Z1952,Z1952⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4163 u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1329,(R Z5399 u112 112),Z1329,Z1329⟩,⟨(R u106 Z2178 106),Z7023,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3211⟩,⟨⟨(R u111 Z751 111),(R (R Z4649 u112 112) u114 114),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1531,Z5978,Z1531,Z1531⟩,⟨(R u16 Z2472 16),(R Z7642 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3775,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1070,Z1070⟩,⟨Z1814,Z6406,Z1814,Z1814⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z279 u78 78),(R (R Z3993 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1182,(R Z5022 u112 112),Z1182,Z1182⟩,⟨Z1975,(R Z6698 u64 64),Z1975,Z1975⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z544 u91 91),Z4238,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1367,(R Z5552 u112 112),Z1367,Z1367⟩,⟨(R Z2215 u47 47),(R Z7172 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z4733 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1560 32),Z6050,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2635,(R Z7684 u64 64),Z2635,Z2635⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1110,Z1110⟩,⟨(R u68 Z1851 68),Z6474,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2834 117)⟩,⟨⟨Z334,(R (R (R Z4024 u14 14) u78 78) u112 112),Z334,Z334⟩,⟨Z1224,(R Z5081 u112 112),Z1224,Z1224⟩,⟨(R u111 Z2018 111),(R Z6873 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z586 68),Z4297,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5698,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2264 u42 42),(R Z7277 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3372⟩,⟨⟨Z917,(R (R (R Z4753 u14 14) u78 78) u91 91),Z917,Z917⟩,⟨Z1595,Z6122,Z1595,Z1595⟩,⟨Z2671,(R Z7747 u64 64),Z2671,Z2671⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z4782 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1663 1),Z6214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2723 53),(R Z7814 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3877,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1135,Z1135⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6546,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z2904⟩,⟨⟨(R u1 Z392 1),(R (R Z4048 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R Z5299 u114 114),Z1300,Z1300⟩,⟨(R Z2077 u112 112),(R Z6981 u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z713 16),Z4470,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1498 u125 125),(R Z5856 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z7556 u64 64),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1771,Z6350,Z1771,Z1771⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z3977 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,Z4936,Z1165,Z1165⟩,⟨Z1961,Z6638,Z1961,Z1961⟩,(R u57 Z2928 57)⟩,⟨⟨(R u106 Z482 106),Z4174,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1337,Z5411,Z1337,Z1337⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z7033 u64 64),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4676 u114 114),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5994,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7651 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨Z1088,(R (R Z4824 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,(R u117 Z2789 117)⟩,⟨⟨Z301,(R (R Z4002 u14 14) u78 78),Z301,Z301⟩,⟨(R u32 Z1187 32),(R Z5040 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1984,(R Z6747 u64 64),Z1984,Z1984⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4254 u91 91),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1399 32),(R Z5573 u114 114),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2224,Z7204,Z2224,Z2224⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z882,(R (R Z4737 u14 14) u78 78),Z882,Z882⟩,⟨Z1564,Z6066,Z1564,Z1564⟩,⟨Z2648,Z7699,Z2648,Z2648⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,(R (R Z4857 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1859 68),(R Z6490 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z341 4),(R (R Z4031 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),(R Z5108 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2026,Z6901,Z2026,Z2026⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z620 u14 14),Z4306,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1469,(R Z5737 u112 112),Z1469,Z1469⟩,⟨(R u106 Z2272 106),(R Z7289 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3378⟩,⟨⟨Z940,(R (R Z4759 u14 14) u78 78),Z940,Z940⟩,⟨(R (R Z1602 u91 91) u96 96),Z6138,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2677,Z7755,Z2677,Z2677⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z4787 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1706 u105 105),Z6238,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2732 53),Z7825,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3881,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R (R Z4894 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1933,(R Z6567 u64 64),Z1933,Z1933⟩,Z2908⟩,⟨⟨(R u65 Z415 65),Z4125,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,(R Z5326 u91 91),Z1311,Z1311⟩,⟨(R Z2081 u112 112),Z6997,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3200⟩,⟨⟨Z743,(R Z4502 u124 124),Z743,Z743⟩,⟨(R u32 Z1502 32),(R Z5866 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R u109 Z2443 109) 111),(R Z7587 u64 64),(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,(R u53 Z2756 53)⟩,⟨⟨(R Z249 u14 14),(R (R Z3984 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1174,(R Z4972 u112 112),Z1174,Z1174⟩,⟨Z1966,Z6658,Z1966,Z1966⟩,(R u121 Z2934 121)⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨Z1346,(R Z5476 u91 91),Z1346,Z1346⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z7067 u64 64),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4683 u114 114) u124 124),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6010,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2575,(R Z7666 u64 64),Z2575,Z2575⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3797,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1098,Z1098⟩,⟨(R u4 Z1828 4),Z6442,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2810 53)⟩,⟨⟨Z315,(R (R Z4007 u14 14) u78 78),Z315,Z315⟩,⟨(R u32 Z1196 32),(R (R Z5044 u114 114) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2005 111),Z6823,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z560 4),Z4272,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R Z5657 u114 114),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2234 111),Z7242,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3339⟩,⟨⟨Z890,(R (R (R Z4744 u14 14) u78 78) u112 112),Z890,Z890⟩,⟨Z1568,Z6082,Z1568,Z1568⟩,⟨Z2660,Z7721,Z2660,Z2660⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3858,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,(R (R Z4871 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u68 Z1864 68),Z6502,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2859⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4036 u14 14) u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1242 57),Z5207,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,(R Z6916 u64 64),Z2035,Z2035⟩,(R Z3073 u64 64)⟩,⟨⟨Z639,(R Z4326 u91 91),Z639,Z639⟩,⟨Z1473,(R Z5801 u112 112),Z1473,Z1473⟩,⟨(R u109 Z2330 109),(R Z7361 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3386⟩,⟨⟨Z966,(R (R Z4764 u14 14) u78 78),Z966,Z966⟩,⟨(R u32 Z1607 32),Z6154,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2689,Z7764,Z2689,Z2689⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1735,Z6254,Z1735,Z1735⟩,⟨(R u117 Z2738 117),(R Z7836 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3885,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1156,(R (R (R Z4898 u14 14) u78 78) u124 124),Z1156,Z1156⟩,⟨Z1942,Z6602,Z1942,Z1942⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z427 65),Z4142,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,(R Z5356 u112 112),Z1320,Z1320⟩,⟨(R u106 Z2174 106),(R Z7015 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3206 u125 125)⟩,⟨⟨(R u111 Z747 111),(R Z4542 u124 124),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1511 32),Z5958,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2447 111),Z7618,(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4814 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1799,Z6386,Z1799,Z1799⟩,(R u53 Z2761 53)⟩,⟨⟨Z264,(R (R Z3988 u14 14) u78 78),Z264,Z264⟩,⟨Z1178,(R Z4996 u114 114),Z1178,Z1178⟩,⟨Z1971,Z6674,Z1971,Z1971⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,⟨⟨Z526,Z4210,Z526,Z526⟩,⟨Z1363,(R (R Z5495 u91 91) u114 114),Z1363,Z1363⟩,⟨Z2198,(R Z7136 u64 64),Z2198,Z2198⟩,(R u111 Z3257 111)⟩,⟨⟨(R u65 Z840 65),(R Z4698 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1556 32),Z6030,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2585,Z7676,Z2585,Z2585⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R (R Z4847 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1836 4),Z6458,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2820 53)⟩,⟨⟨Z329,(R (R Z4016 u14 14) u78 78),Z329,Z329⟩,⟨Z1209,(R Z5070 u124 124),Z1209,Z1209⟩,⟨(R u111 Z2011 111),(R Z6847 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z566 4),(R Z4290 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5692 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2247,(R Z7256 u64 64),Z2247,Z2247⟩,Z3353⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4748 u14 14) u78 78) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1572,Z6102,Z1572,Z1572⟩,⟨Z2666,Z7735,Z2666,Z2666⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3862,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,(R (R Z4875 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 Z1900 117),Z6518,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z6958 u64 64),Z2053,Z2053⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 Z645 109),(R Z4354 u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1479,(R (R Z5842 u112 112) u114 114),Z1479,Z1479⟩,⟨Z2362,(R Z7397 u64 64),Z2362,Z2362⟩,Z3415⟩,⟨⟨Z970,(R (R (R Z4769 u14 14) u78 78) u91 91),Z970,Z970⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6178,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R (R Z2713 u114 114) u124 124),Z7782,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R (R Z4779 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6202,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7790 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3874,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1130,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1130,Z1130⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6533,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,Z2901⟩,⟨⟨(R Z384 u80 80),(R (R Z4045 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1282 u91 91),(R Z5293 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2066,Z6976,Z2066,Z2066⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z708 16),Z4378,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R Z1495 u125 125),(R Z5852 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2382 109),(R Z7530 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4798 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1761 u114 114),Z6278,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2745 117),(R Z7845 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3974 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,(R (R Z4903 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1954,(R Z6626 u64 64),Z1954,Z1954⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z464 u42 42),(R Z4166 u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1331,(R (R Z5400 u112 112) u124 124),Z1331,Z1331⟩,⟨(R u106 Z2180 106),(R Z7026 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z752 u80 80),(R (R Z4650 u112 112) u114 114),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1533,Z5982,Z1533,Z1533⟩,⟨(R (R Z2475 u47 47) u64 64),Z7646,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3776,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R (R Z4821 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1815,Z6410,Z1815,Z1815⟩,(R u117 Z2783 117)⟩,⟨⟨(R Z280 u78 78),(R (R Z3994 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1183,(R Z5026 u124 124),Z1183,Z1183⟩,⟨Z1976,(R Z6710 u64 64),Z1976,Z1976⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z545 u91 91),(R Z4242 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1394,(R (R Z5566 u112 112) u114 114),Z1394,Z1394⟩,⟨(R u111 Z2220 111),Z7177,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z4734 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1561 32),Z6054,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2639,(R Z7687 u64 64),Z2639,Z2639⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,(R (R Z4854 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u68 Z1853 68),Z6478,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),(R Z5082 u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2021 111),(R Z6880 u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z587 68),Z4298,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5699 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2266 u42 42),Z7278,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3373⟩,⟨⟨Z926,(R (R Z4754 u14 14) u78 78),Z926,Z926⟩,⟨Z1599,Z6126,Z1599,Z1599⟩,⟨Z2672,Z7750,Z2672,Z2672⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z4783 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1680,Z6218,Z1680,Z1680⟩,⟨(R u53 Z2725 53),(R Z7817 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3878,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1136,(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),Z1136,Z1136⟩,⟨Z1924,Z6550,Z1924,Z1924⟩,Z2905⟩,⟨⟨(R u1 Z396 1),Z4106,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1302,(R Z5302 u114 114),Z1302,Z1302⟩,⟨(R Z2078 u112 112),Z6982,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3183⟩,⟨⟨Z716,(R Z4486 u112 112),Z716,Z716⟩,⟨(R Z1499 u125 125),(R Z5859 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z7573,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1773,Z6354,Z1773,Z1773⟩,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z225,(R (R Z3978 u14 14) u78 78),Z225,Z225⟩,⟨Z1166,Z4951,Z1166,Z1166⟩,⟨Z1963,Z6646,Z1963,Z1963⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z487 u78 78),Z4182,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R Z5416 u124 124),Z1338,Z1338⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z7036 u64 64),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u16 Z767 16),(R Z4678 u114 114),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5998,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7655,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R (R Z4825 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u4 Z1822 4),Z6426,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2807 53)⟩,⟨⟨Z302,(R (R Z4003 u14 14) u78 78),Z302,Z302⟩,⟨(R u32 Z1190 32),(R Z5041 u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z1998 u47 47),(R Z6763 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z554 4),Z4258,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R Z5576 u114 114),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2225,(R Z7237 u64 64),Z2225,Z2225⟩,Z3321⟩,⟨⟨Z885,(R (R Z4739 u14 14) u78 78),Z885,Z885⟩,⟨Z1565,Z6070,Z1565,Z1565⟩,⟨Z2649,Z7701,Z2649,Z2649⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,(R (R Z4858 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1860 68),(R Z6491 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4032 u14 14) u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1234 u96 96),Z5114,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2030,Z6906,Z2030,Z2030⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4310,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1470,(R Z5739 u114 114),Z1470,Z1470⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7292 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3382⟩,⟨⟨Z941,(R (R (R Z4761 u14 14) u78 78) u112 112),Z941,Z941⟩,⟨(R Z1603 u96 96),Z6142,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2678,(R Z7758 u64 64),Z2678,Z2678⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R (R Z4788 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z7829 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3882,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1151,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1151,Z1151⟩,⟨Z1935,Z6570,Z1935,Z1935⟩,Z2909⟩,⟨⟨(R u65 Z418 65),Z4127,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R Z5333 u112 112),Z1316,Z1316⟩,⟨(R Z2082 u112 112),(R Z7000 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3203⟩,⟨⟨(R u111 Z744 111),(R Z4529 u114 114),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1504 32),(R Z5867 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2444 111),(R Z7596 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z250 u14 14),(R (R Z3985 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1175,Z4978,Z1175,Z1175⟩,⟨Z1968,Z6666,Z1968,Z1968⟩,(R u121 Z2936 121)⟩,⟨⟨Z514,(R Z4194 u91 91),Z514,Z514⟩,⟨Z1347,(R (R Z5492 u91 91) u112 112),Z1347,Z1347⟩,⟨Z2189,Z7084,Z2189,Z2189⟩,Z3246⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R Z4686 u114 114),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨Z2576,(R Z7672 u64 64),Z2576,Z2576⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R (R Z4844 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1831 4),(R Z6446 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2817 53)⟩,⟨⟨Z321,(R (R Z4008 u14 14) u78 78),Z321,Z321⟩,⟨(R u32 Z1197 32),(R Z5046 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2007,(R Z6828 u64 64),Z2007,Z2007⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z561 4),Z4278,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R Z5660 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2235,Z7243,Z2235,Z2235⟩,Z3341⟩,⟨⟨Z895,(R (R (R Z4745 u14 14) u78 78) u114 114),Z895,Z895⟩,⟨Z1569,Z6086,Z1569,Z1569⟩,⟨Z2661,(R Z7722 u64 64),Z2661,Z2661⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3859,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1122,(R (R Z4872 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1865,Z6506,Z1865,Z1865⟩,Z2878⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1245 57),(R Z5208 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2038,Z6921,Z2038,Z2038⟩,(R Z3074 u64 64)⟩,⟨⟨(R u109 Z640 109),(R Z4334 u91 91),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1475,(R Z5803 u114 114),Z1475,Z1475⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z7382 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3390⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1608 32),Z6162,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2690,(R Z7765 u64 64),Z2690,Z2690⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z4794 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1736 u42 42),Z6262,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2740 117),Z7838,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3886,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,(R (R Z4899 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1945,Z6606,Z1945,Z1945⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z430 65),Z4146,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,Z5362,Z1325,Z1325⟩,⟨(R u106 Z2175 106),Z7018,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3207 u125 125)⟩,⟨⟨Z748,Z4546,Z748,Z748⟩,⟨(R u32 Z1513 32),Z5962,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u111 Z2452 111) u112 112),Z7619,(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4815 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,Z6394,Z1805,Z1805⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1179,(R Z5005 u112 112),Z1179,Z1179⟩,⟨Z1972,Z6682,Z1972,Z1972⟩,Z2946⟩,⟨⟨(R Z540 u91 91),(R Z4230 u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1364,(R Z5504 u91 91),Z1364,Z1364⟩,⟨Z2199,(R Z7151 u64 64),Z2199,Z2199⟩,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1557 32),Z6034,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,(R Z7677 u64 64),Z2613,Z2613⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1104,(R (R Z4848 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1837 4),Z6462,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2821 53)⟩,⟨⟨Z330,(R (R (R Z4021 u14 14) u78 78) u112 112),Z330,Z330⟩,⟨Z1211,Z5072,Z1211,Z1211⟩,⟨(R u111 Z2012 111),Z6851,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z574 68),(R Z4291 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5693 u114 114),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2248,Z7258,Z2248,Z2248⟩,Z3355⟩,⟨⟨(R Z914 u114 114),(R (R Z4749 u14 14) u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1573,Z6106,Z1573,Z1573⟩,⟨Z2667,Z7736,Z2667,Z2667⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3864,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),Z1126,Z1126⟩,⟨(R u117 Z1903 117),Z6526,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2893⟩,⟨⟨(R u68 Z367 68),(R (R Z4041 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5247,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,Z6962,Z2055,Z2055⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z646 u78 78),(R (R Z4358 u91 91) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1481,(R Z5843 u112 112),Z1481,Z1481⟩,⟨(R (R (R Z2370 u14 14) u42 42) u45 45),Z7506,(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R (R Z2370 u14 14) u42 42) u45 45)⟩,Z3417⟩,⟨⟨(R u4 Z973 4),(R (R Z4773 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6182,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R (R Z2714 u114 114) u124 124),Z7783,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30849 ok30849)
