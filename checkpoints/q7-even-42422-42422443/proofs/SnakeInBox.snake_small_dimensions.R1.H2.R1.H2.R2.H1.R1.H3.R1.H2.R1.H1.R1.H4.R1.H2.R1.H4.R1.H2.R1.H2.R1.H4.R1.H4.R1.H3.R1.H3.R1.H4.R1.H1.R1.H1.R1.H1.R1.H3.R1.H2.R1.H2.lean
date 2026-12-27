import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19889 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 125358553464916) (lf 90119) (lf 90119)) (node (lf 34637770711055) (lf 7231916387398939181068) (lf 34637770711055) (lf 34637770711055)) (node (lf 104576584825607806998102042) (lf 990896377800671288) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473719)) (node (node (lf 7453250302387237781643) (lf 1022424876948422668) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450145) (lf 936826793187803150) (lf 1450145) (lf 1450145)) (lf 1071984270166999206) (lf 3441009)) (node (node (lf 5838659603) (lf 1130524462816133142) (lf 5838659603) (lf 5838659603)) (node (lf 51132727140421) (lf 6494001593950499291158) (lf 51132727140421) (lf 51132727140421)) (lf 8523735087) (lf 126450682724396)) (node (node (lf 6375530511) (lf 1022438073504071728) (lf 6375530511) (lf 6375530511)) (node (lf 14295916739) (lf 6494001599448057430048) (lf 14295916739) (lf 14295916739)) (lf 8523604031) (lf 17046683700))) (node (node (node (lf 1335443) (lf 1144031961553010774) (lf 1335443) (lf 1335443)) (node (lf 100067571941522) (lf 8191020979543525720078) (lf 100067571941522) (lf 100067571941522)) (node (lf 1567320846287667276) (lf 8560289163674697580624) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3227973)) (node (node (lf 113259362508934) (lf 1130500273023090702) (lf 113259362508934) (lf 113259362508934)) (node (lf 97926681115941660810297348) (lf 6493929535256949604372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117020816129425576) (lf 3539325)) (node (node (lf 5972959257) (lf 1130524463084568602) (lf 5972959257) (lf 5972959257)) (node (lf 121509793800333) (lf 8191210135125922136086) (lf 121509793800333) (lf 121509793800333)) (lf 811091) (lf 15301640236)) (node (node (lf 1351717) (lf 1022431477373730878) (lf 1351717) (lf 1351717)) (node (lf 121510599237781) (lf 7674701306558673305632) (lf 121510599237781) (lf 121510599237781)) (lf 3178761) (lf 9150611981338590085174))) (node (node (node (lf 1171591) (lf 139653412798566) (lf 1171591) (lf 1171591)) (node (lf 104465887019158) (lf 6493947546356924235790) (lf 104465887019158) (lf 104465887019158)) (lf 140202699612375) (lf 3408215)) (node (node (lf 14026940559) (lf 1022405086275698708) (lf 14026940559) (lf 14026940559)) (node (lf 1035941177349128326) (lf 7305703368091958116372) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1941707) (lf 1105978)) (node (node (lf 1269909) (lf 1130524463487221792) (lf 1269909) (lf 1269909)) (node (lf 122609573945543) (lf 8117288053041151606810) (lf 122609573945543) (lf 122609573945543)) (lf 8389566517) (lf 13825065006)) (node (node (lf 819747502366670982) (lf 1130525566220091472) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 119311441748119) (lf 8117423166527531106340) (lf 119311441748119) (lf 119311441748119)) (lf 3195157) (lf 139646433460282))) (node (node (node (lf 1384593) (lf 1144040757646032998) (lf 1384593) (lf 1384593)) (node (lf 1564735) (lf 8191075022739054264334) (lf 1564735) (lf 1564735)) (lf 107598678076773038304280644) (lf 3375461)) (node (node (lf 10403111059) (lf 720658410395402262) (lf 10403111059) (lf 10403111059)) (node (lf 6107537483) (lf 7674539171474529533974) (lf 6107537483) (lf 6107537483)) (lf 8389501029) (lf 917511)) (node (node (lf 2214813711) (lf 124805710282790) (lf 2214813711) (lf 2214813711)) (node (lf 62127843434573) (lf 8191210137324945391642) (lf 62127843434573) (lf 62127843434573)) (lf 8121032761) (lf 475188)) (node (node (lf 11879653543) (lf 5682272791614206427148) (lf 11879653543) (lf 11879653543)) (node (lf 136903762043033) (lf 999895880608186416) (lf 136903762043033) (lf 136903762043033)) (lf 3260711) (lf 1035940071998275660)))) (node (node (node (node (lf 286731) (lf 14228095060) (lf 286731) (lf 286731)) (node (lf 91277957943849737030778894) (lf 999876089398886412) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029675210) (lf 8117450202418946539582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277113)) (node (node (lf 9887797121270329483268) (lf 1022439170599796748) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 13356277955) (lf 7305766415188206534670) (lf 13356277955) (lf 13356277955)) (lf 62129454243941) (lf 3424627)) (node (node (lf 819738705199775878) (lf 1022407285701640218) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 100344827939109294114947140) (lf 7010555464011580047382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718415) (lf 100059450884140)) (node (node (lf 10551960982613844508686) (lf 1044959919931719728) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14430134419) (lf 8117315077937450762272) (lf 14430134419) (lf 14430134419)) (lf 140204511707326) (lf 139646433460276))) (node (node (node (lf 106501) (lf 136354072559706) (lf 106501) (lf 106501)) (node (lf 1499191) (lf 6124994650483552600078) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3211591)) (node (node (lf 2214731791) (lf 1022431474152505358) (lf 2214731791) (lf 2214731791)) (node (lf 125908377247941) (lf 8191029990041315360788) (lf 125908377247941) (lf 125908377247941)) (lf 893003) (lf 3441023)) (node (node (lf 14563877015) (lf 1022408385615937568) (lf 14563877015) (lf 14563877015)) (node (lf 8707854109071898132620) (lf 8117450180428713984022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056419) (lf 1015852)) (node (node (lf 88255274414891845003001860) (lf 1022431477776384068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 990910679573217428) (lf 7305793446681575456800) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293449) (lf 14227767354))) (node (node (node (lf 204817) (lf 16644014200) (lf 204817) (lf 204817)) (node (lf 31339772813353) (lf 7305604285601620901902) (lf 31339772813353) (lf 31339772813353)) (lf 139652943790294) (lf 3227993)) (node (node (lf 14027071633) (lf 1022413882368851988) (lf 14027071633) (lf 14027071633)) (node (lf 4899528773) (lf 8117423157731438084116) (lf 4899528773) (lf 4899528773)) (lf 1958091) (lf 13825531982)) (node (node (lf 1810587) (lf 1022408385884373028) (lf 1810587) (lf 1810587)) (node (lf 131405666967695) (lf 7674584209669826576410) (lf 131405666967695) (lf 131405666967695)) (lf 8523817079) (lf 116555749425198)) (node (node (lf 1384489) (lf 1044959922884509788) (lf 1384489) (lf 1384489)) (node (lf 122609976533143) (lf 8117360117232259432486) (lf 122609976533143) (lf 122609976533143)) (lf 3326229) (lf 117661435084876))) (node (node (node (lf 1006739467) (lf 138003608264798) (lf 1006739467) (lf 1006739467)) (node (lf 4228341807) (lf 7674584203072756809742) (lf 4228341807) (lf 4228341807)) (lf 130307766132901) (lf 3408231)) (node (node (lf 14161240211) (lf 792716004433461270) (lf 14161240211) (lf 14161240211)) (node (lf 99739700883462732043010058) (lf 6125039690877872898070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8389500973) (lf 1089660)) (node (node (lf 4228128791) (lf 1022435873809694758) (lf 4228128791) (lf 4228128791)) (node (lf 114912858316945) (lf 8117504225823265783834) (lf 114912858316945) (lf 114912858316945)) (lf 2040024) (lf 1035941170838618164)) (node (node (lf 15637815465) (lf 7674521151578461880332) (lf 15637815465) (lf 15637815465)) (node (lf 1117012018962530456) (lf 8191210149419573297200) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3457325) (lf 117661569302606)))) (node (node (node (node (lf 1138821) (lf 119861129461846) (lf 1138821) (lf 1138821)) (node (lf 11215841098488869093392) (lf 8560226075896518934540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956382669815962) (lf 8191291221909447508030) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440955)) (node (node (lf 1171471) (lf 1022399588314824718) (lf 1171471) (lf 1171471)) (node (lf 14161600707) (lf 8117504219226196017166) (lf 14161600707) (lf 14161600707)) (lf 66528037642341) (lf 3252619)) (node (node (lf 1253401) (lf 124804904976410) (lf 1253401) (lf 1253401)) (node (lf 112713566560397) (lf 8191147084731138834454) (lf 112713566560397) (lf 112713566560397)) (lf 7584161841) (lf 927853678659469356)) (node (node (lf 1319057) (lf 124808529051704) (lf 1319057) (lf 1319057)) (node (lf 1744981) (lf 7674638256163890004000) (lf 1744981) (lf 1744981)) (lf 8523849841) (lf 116560447045686))) (node (node (node (lf 1155205) (lf 126459138850916) (lf 1155205) (lf 1155205)) (node (lf 34638307581975) (lf 7231799294908138962958) (lf 34638307581975) (lf 34638307581975)) (lf 6376087639) (lf 3162443)) (node (node (lf 3288473613) (lf 1130524462279262222) (lf 3288473613) (lf 3288473613)) (node (lf 8412670172895966150788) (lf 8117261028144852451348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 909355) (lf 1089582)) (node (node (lf 6107127827) (lf 137999447162912) (lf 6107127827) (lf 6107127827)) (node (lf 52232238784583) (lf 8560226081394077073430) (lf 52232238784583) (lf 52232238784583)) (lf 1859763) (lf 426030)) (node (node (lf 1026913085091496068) (lf 1044959921273897028) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1761367) (lf 8117504229121800667168) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 15435874362))) (node (node (node (lf 598057) (lf 1035953266943115364) (lf 598057) (lf 598057)) (node (lf 94300641405253634983526424) (lf 6051252710184853962766) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 827491) (lf 3440987)) (node (node (lf 1543675923) (lf 1022424877485293588) (lf 1543675923) (lf 1543675923)) (node (lf 5436416069) (lf 8191345242015231868948) (lf 5436416069) (lf 5436416069)) (lf 2056395) (lf 14362402902)) (node (node (lf 1319053) (lf 1022424878559035428) (lf 1319053) (lf 1319053)) (node (lf 131406606491791) (lf 7231916395095520575514) (lf 131406606491791) (lf 131406606491791)) (lf 8523800679) (lf 15301640238)) (node (node (lf 7046766631) (lf 5903597691702104670220) (lf 7046766631) (lf 7046766631)) (node (lf 999917328870719638) (lf 990883183661088806) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490079) (lf 13691125836))) (node (node (node (lf 10403029131) (lf 1022401787203895308) (lf 10403029131) (lf 10403029131)) (node (lf 69823216672815) (lf 8117315068041846112270) (lf 69823216672815) (lf 69823216672815)) (lf 1044961022799544484) (lf 3309929)) (node (node (lf 10182981044251920580612) (lf 855766399216762902) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13758980235) (lf 7231844335302459260950) (lf 13758980235) (lf 13758980235)) (lf 7584211047) (lf 1035953267547095140)) (node (node (lf 6375858209) (lf 124806381371440) (lf 6375858209) (lf 6375858209)) (node (lf 14027440272) (lf 8560280126788628873242) (lf 14027440272) (lf 14027440272)) (lf 1007707) (lf 14630469684)) (node (node (lf 11476942986) (lf 7674539165976971395084) (lf 11476942986) (lf 11476942986)) (node (lf 52233044189259) (lf 8191246178216592326704) (lf 52233044189259) (lf 52233044189259)) (lf 3457327) (lf 125358150811726)))) (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (node (lf 3959857203) (lf 5903624714399380570126) (lf 3959857203) (lf 3959857203)) (node (lf 68725718605901) (lf 8560280146579838173246) (lf 68725718605901) (lf 68725718605901)) (lf 3350935)) (node (node (lf 81605370723237347941498886) (lf 1130491476929937422) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 55531042054213) (lf 8560280120191559106574) (lf 55531042054213) (lf 55531042054213)) (lf 136904835915945) (lf 3375485)) (node (node (lf 5972893719) (lf 1130512368456482842) (lf 5972893719) (lf 5972893719)) (node (lf 130306960662733) (lf 999881586957025302) (lf 130306960662733) (lf 130306960662733)) (lf 958547) (lf 13825065004)) (node (node (lf 12013838499) (lf 138003608223800) (lf 12013838499) (lf 12013838499)) (node (lf 121510599237843) (lf 855771894291824672) (lf 121510599237843) (lf 121510599237843)) (lf 3416479) (lf 136351656640566))) (node (node (node (lf 122887) (lf 139653278580836) (lf 122887) (lf 122887)) (node (lf 105015642841255) (lf 8191029986742780477454) (lf 105015642841255) (lf 105015642841255)) (lf 6376054863) (lf 3490127)) (node (node (lf 5436219409) (lf 1044913187130769422) (lf 5436219409) (lf 5436219409)) (node (lf 98530627489893313900199942) (lf 7674566191972782178324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288176133264657432618) (lf 139646903238708)) (node (node (lf 119857170497674) (lf 1130512368859136032) (lf 119857170497674) (lf 119857170497674)) (node (lf 100949364644900102929432590) (lf 7010483408616565243930) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121131093) (lf 475182)) (node (node (lf 56628003266595) (lf 1044959921408114758) (lf 56628003266595) (lf 56628003266595)) (node (lf 103367511432038939215151174) (lf 8560289137286418513952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383) (lf 17046683706))) (node (node (node (lf 1384583) (lf 9372063007504822370404) (lf 1384583) (lf 1384583)) (node (lf 11585104751532957909018) (lf 7231844330904412749838) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1859779) (lf 3195229)) (node (node (lf 10134659219) (lf 1022439171136667668) (lf 10134659219) (lf 10134659219)) (node (lf 7047094345) (lf 693636809745448982) (lf 7047094345) (lf 7047094345)) (lf 7584194661) (lf 15301927012)) (node (node (lf 1810581) (lf 1022439172210409508) (lf 1810581) (lf 1810581)) (node (lf 8781650092566125297806) (lf 8560081968405024210970) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986798647) (lf 1015854)) (node (node (lf 3825606697) (lf 5903624713299868942348) (lf 3825606697) (lf 3825606697)) (node (lf 12691760790363645214744) (lf 8191210143922015158310) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326241) (lf 8486529206778466173004))) (node (node (node (lf 11476787339) (lf 1022408384273760268) (lf 11476787339) (lf 11476787339)) (node (lf 17047216310) (lf 8117360104038119899150) (lf 17047216310) (lf 17047216310)) (lf 108203214782563847118798918) (lf 3539307)) (node (node (lf 14295441557) (lf 1130517865746268182) (lf 14295441557) (lf 14295441557)) (node (lf 1679437) (lf 8191075027137100775446) (lf 1679437) (lf 1679437)) (lf 8523735143) (lf 376876)) (node (node (lf 4228079631) (lf 936845486160740400) (lf 4228079631) (lf 4228079631)) (node (lf 6107603027) (lf 7010501426313609642016) (lf 6107603027) (lf 6107603027)) (lf 8389566557) (lf 15435874356)) (node (node (lf 11068532857727317475340) (lf 7674566187574735667212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584825608357357961290) (lf 8191345257408394657840) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424565) (lf 139651802185806))))) (node (node (node (node (node (lf 155655) (lf 126458065109076) (lf 155655) (lf 155655)) (node (lf 91277957943850287122169894) (lf 7674638245168773726220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610379350171) (lf 999903577189630008) (lf 122610379350171) (lf 122610379350171)) (lf 3522871)) (node (node (lf 1155085) (lf 1022425976460066828) (lf 1155085) (lf 1155085)) (node (lf 12752126112) (lf 990869989521555470) (lf 12752126112) (lf 12752126112)) (lf 1044962122311188646) (lf 3482023)) (node (node (lf 5838921751) (lf 1044959918186889238) (lf 5838921751) (lf 5838921751)) (node (lf 44535388872717) (lf 7305658333195195957270) (lf 44535388872717) (lf 44535388872717)) (lf 7449731119) (lf 7516618796)) (node (node (lf 6375858199) (lf 1130524464560963632) (lf 6375858199) (lf 6375858199)) (node (lf 14295916691) (lf 747685502832132128) (lf 14295916691) (lf 14295916691)) (lf 115457101795695841518534718) (lf 1144039658134208564))) (node (node (node (lf 1597587) (lf 125358956118106) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 5682272792713718054926) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733455565) (lf 8560289170271767347292) (lf 121510733455565) (lf 121510733455565)) (lf 3293509)) (node (node (lf 113259295359110) (lf 124804099670030) (lf 113259295359110) (lf 113259295359110)) (node (lf 117111747289283) (lf 675621311724306452) (lf 117111747289283) (lf 117111747289283)) (lf 136355080093864) (lf 3359103)) (node (node (lf 5973155865) (lf 1130525562596212762) (lf 5973155865) (lf 5973155865)) (node (lf 8707854109071898132676) (lf 8560145016600784257046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059) (lf 15435874348)) (node (node (lf 55528357437477) (lf 972881979761164350) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311307415701) (lf 8117423164328507850784) (lf 119311307415701) (lf 119311307415701)) (lf 3211529) (lf 9150620988537844842550))) (node (node (node (lf 1237127) (lf 16643981424) (lf 1237127) (lf 1237127)) (node (lf 100617260679318) (lf 693632411698937870) (lf 100617260679318) (lf 100617260679318)) (lf 140202699612367) (lf 3424599)) (node (node (lf 10805715085) (lf 1130491477332590612) (lf 10805715085) (lf 10805715085)) (node (lf 1035945575395639430) (lf 7674638249566820237332) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941675) (lf 13691297868)) (node (node (lf 14832328853) (lf 1022439171941974048) (lf 14832328853) (lf 14832328853)) (node (lf 114912858267791) (lf 8191075029336124031002) (lf 114912858267791) (lf 114912858267791)) (lf 7852564565) (lf 1035941170838618158)) (node (node (lf 1035920284480454790) (lf 1044959922079203408) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122610110881991) (lf 8191210142822503530532) (lf 122610110881991) (lf 122610110881991)) (lf 3227925) (lf 113263388508236))) (node (node (node (lf 1384601) (lf 139646433460336) (lf 1384601) (lf 1384601)) (node (lf 34638576148527) (lf 8560009904213916385294) (lf 34638576148527) (lf 34638576148527)) (lf 107598678076773038304280612) (lf 3424613)) (node (node (lf 12013723795) (lf 1022405086409916438) (lf 12013723795) (lf 12013723795)) (node (lf 5302214723) (lf 8117261029244364079126) (lf 5302214723) (lf 5302214723)) (lf 7315693645) (lf 1106032)) (node (node (lf 4228128795) (lf 1022424878693253158) (lf 4228128795) (lf 4228128795)) (node (lf 62127843418185) (lf 7674728324857902694426) (lf 62127843418185) (lf 62127843418185)) (lf 8120901689) (lf 139646432919604)) (node (node (lf 15637749927) (lf 5903633720499123699724) (lf 15637749927) (lf 15637749927)) (node (lf 136903762026649) (lf 1044931877552980016) (lf 136903762026649) (lf 136903762026649)) (lf 3309863) (lf 9150621000632472748108)))) (node (node (node (node (lf 548875) (lf 139652204838996) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 8117423153333391573004) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675162) (lf 7969885257028256448574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309881)) (node (node (lf 13758472331) (lf 1130525561656688652) (lf 13758472331) (lf 13758472331)) (node (lf 13624713411) (lf 7674701296663068655630) (lf 13624713411) (lf 13624713411)) (lf 66527500755045) (lf 3473779)) (node (node (lf 963853893275631750) (lf 1022408385213284378) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 121510062301387) (lf 7231916392896497319958) (lf 121510062301387) (lf 121510062301387)) (lf 7584210993) (lf 918834384642424876)) (node (node (lf 10551960982613441822734) (lf 124807320944696) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14698569923) (lf 792721499105919008) (lf 14698569923) (lf 14698569923)) (lf 140204511576254) (lf 12214288438))) (node (node (node (lf 172037) (lf 14630748250) (lf 172037) (lf 172037)) (node (lf 34638441930791) (lf 6493929531958414721038) (lf 34638441930791) (lf 34638441930791)) (lf 121510666338508) (lf 3227975)) (node (node (lf 3288473615) (lf 972855591482097678) (lf 3288473615) (lf 3288473615)) (node (lf 954875284410613892) (lf 5903651739295679725588) (lf 954875284410613892) (lf 954875284410613892)) (lf 892971) (lf 3473791)) (node (node (lf 14563877013) (lf 1022413883174158368) (lf 14563877013) (lf 14563877013)) (node (lf 8707854107422429315212) (lf 7674737329858134196246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056403) (lf 17046683692)) (node (node (lf 88255274414894044227608580) (lf 1022435875822960708) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 972894631594852500) (lf 7674728328156437577760) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326217) (lf 116555749425210))) (node (node (node (lf 335889) (lf 139654620758136) (lf 335889) (lf 335889)) (node (lf 31339772813337) (lf 7674539167076483022862) (lf 31339772813337) (lf 31339772813337)) (lf 139652943790286) (lf 3277145)) (node (node (lf 14027202705) (lf 124804502323220) (lf 14027202705) (lf 14027202705)) (node (lf 5436416071) (lf 8191210134026410508308) (lf 5436416071) (lf 5436416071)) (lf 1958059) (lf 14227767303)) (node (node (lf 10805747853) (lf 1022413883442593828) (lf 10805747853) (lf 10805747853)) (node (lf 122609439695047) (lf 8117306067439661121562) (lf 122609439695047) (lf 122609439695047)) (lf 8121147495) (lf 14362001454)) (node (node (lf 2751782949) (lf 1044959923018727518) (lf 2751782949) (lf 2751782949)) (node (lf 999917878962176198) (lf 8191147093527231856678) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162391) (lf 119860458373196))) (node (node (node (lf 1812045835) (lf 1022395190134030348) (lf 1812045835) (lf 1812045835)) (node (lf 69823216705583) (lf 8191093037137563779086) (lf 69823216705583) (lf 69823216705583)) (lf 128108474179749) (lf 3424615)) (node (node (lf 7748434236364146507923) (lf 1022413882503069718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893214411) (lf 6493974572352735019030) (lf 13893214411) (lf 13893214411)) (lf 15906676941) (lf 1106044)) (node (node (lf 6375612439) (lf 1022438072832983078) (lf 6375612439) (lf 6375612439)) (node (lf 14027440332) (lf 8191291202118238208026) (lf 14027440332) (lf 14027440332)) (lf 16712007896) (lf 14227767348)) (node (node (lf 3154485291) (lf 8117243009348296425484) (lf 3154485291) (lf 3154485291)) (node (lf 136354006220952) (lf 7674728336952530599984) (lf 136354006220952) (lf 136354006220952)) (lf 3522861) (lf 9371909873022863589454)))) (node (node (node (node (lf 1204357) (lf 9371927891819419615318) (lf 1204357) (lf 1204357)) (node (lf 11879645328) (lf 8191345237617185357836) (lf 11879645328) (lf 11879645328)) (node (lf 1810525) (lf 8191327250706466537534) (lf 1810525) (lf 1810525)) (lf 3473723)) (node (node (lf 3154255887) (lf 1022401787338113038) (lf 3154255887) (lf 3154255887)) (node (lf 8338874188302428700867) (lf 8191291195521168441358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500738633) (lf 3449251)) (node (node (lf 1677910037) (lf 1022424877887946778) (lf 1677910037) (lf 1677910037)) (node (lf 121510062301381) (lf 8560081966206000955414) (lf 121510062301381) (lf 121510062301381)) (lf 7583965233) (lf 963882476215304236)) (node (node (lf 2617548835) (lf 124809065988152) (lf 2617548835) (lf 2617548835)) (node (lf 51133264076869) (lf 8117360113933724549152) (lf 51133264076869) (lf 51133264076869)) (lf 8523817073) (lf 963870384137617462))) (node (node (node (lf 1220741) (lf 15301738596) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855654) (lf 7305586271203111387150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 69825364451407) (lf 3457357)) (node (node (lf 5435957261) (lf 1022439170734014478) (lf 5435957261) (lf 5435957261)) (node (lf 1026937276964839556) (lf 6493974571253223391252) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 811083) (lf 1105966)) (node (node (lf 6107389979) (lf 1022424878290599968) (lf 6107389979) (lf 6107389979)) (node (lf 44535523106831) (lf 8191345243114743496726) (lf 44535523106831) (lf 44535523106831)) (lf 1728691) (lf 100059450884142)) (node (node (lf 125355399856260) (lf 1022431477910601798) (lf 125355399856260) (lf 125355399856260)) (node (lf 48934106488855) (lf 8191291205416773091360) (lf 48934106488855) (lf 48934106488855)) (lf 3260685) (lf 917562))) (node (node (node (lf 79791760605869320014184452) (lf 9371981942711529554020) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11511308765289750265880) (lf 6493974567954688507918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 843875) (lf 3473755)) (node (node (lf 1812111379) (lf 1022425976996937748) (lf 1812111379) (lf 1812111379)) (node (lf 5973286981) (lf 5903651740395191353366) (lf 5973286981) (lf 5973286981)) (lf 1663147) (lf 14630821978)) (node (node (lf 1810593) (lf 1022425978070679588) (lf 1810593) (lf 1810593)) (node (lf 8781650092566125297862) (lf 7674638252865355120666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800663) (lf 15435874350)) (node (node (lf 3288670245) (lf 6493893502061884063756) (lf 3288670245) (lf 3288670245)) (node (lf 1777753) (lf 1044926379994841126) (lf 1777753) (lf 1777753)) (lf 3211553) (lf 136353133035596))) (node (node (node (lf 11476770955) (lf 1022405085738827788) (lf 11476770955) (lf 11476770955)) (node (lf 8523341879) (lf 792711603501269006) (lf 8523341879) (lf 8523341879)) (lf 1062975421309026468) (lf 3359083)) (node (node (lf 83418980840614172431630340) (lf 1022424877619511318) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14698537163) (lf 7305631311597431685142) (lf 14698537163) (lf 14698537163)) (lf 8523751535) (lf 1144039658604183652)) (node (node (lf 1812127759) (lf 1022421580829409328) (lf 1812127759) (lf 1812127759)) (node (lf 14027423888) (lf 8560289133987883630618) (lf 14027423888) (lf 14027423888)) (lf 1007675) (lf 119854284357684)) (node (node (lf 26941055082509) (lf 8117261023746805940236) (lf 26941055082509) (lf 26941055082509)) (node (lf 52233044189211) (lf 8560181059691454447664) (lf 52233044189211) (lf 52233044189211)) (lf 3522863) (lf 13825343566)))) (node (node (node (node (lf 1204363) (lf 14362312790) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 6493920524759159963662) (lf 3959873587) (lf 3959873587)) (node (lf 68725718556749) (lf 8191291225207982391364) (lf 68725718556749) (lf 68725718556749)) (lf 3547567)) (node (node (lf 113809185431691) (lf 1022407284896333838) (lf 113809185431691) (lf 113809185431691)) (node (lf 55531042086981) (lf 8560289127390813863950) (lf 55531042086981) (lf 55531042086981)) (lf 136904835899561) (lf 3416479)) (node (node (lf 2214797333) (lf 1022431474957811738) (lf 2214797333) (lf 2214797333)) (node (lf 121510062301325) (lf 1044917583901818902) (lf 121510062301325) (lf 121510062301325)) (lf 958515) (lf 14227767340)) (node (node (lf 11476983971) (lf 127558583386168) (lf 11476983971) (lf 11476983971)) (node (lf 119311307530437) (lf 936836688792453152) (lf 119311307530437) (lf 119311307530437)) (lf 3514795) (lf 12214829110))) (node (node (node (lf 188423) (lf 15435956326) (lf 188423) (lf 188423)) (node (lf 105015642841239) (lf 8559964868217642598414) (lf 105015642841239) (lf 105015642841239)) (lf 8523604055) (lf 3211601)) (node (node (lf 9731956877) (lf 1022399588717477908) (lf 9731956877) (lf 9731956877)) (node (lf 98531217785703672605851654) (lf 8191075026037589147668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958125) (lf 12214902838)) (node (node (lf 10805797013) (lf 1022431475360464928) (lf 10805797013) (lf 10805797013)) (node (lf 100949364644899552838074382) (lf 7231844337501482516506) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121131061) (lf 139646432919598)) (node (node (lf 56628540203047) (lf 1022438075651555408) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511432038939215151126) (lf 7674638258362913259556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535) (lf 1144039658134208570))) (node (node (node (lf 1187973) (lf 1144039658134405220) (lf 1187973) (lf 1187973)) (node (lf 11585104751532957843482) (lf 7305631307199385174030) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1859747) (lf 3342685)) (node (node (lf 10403094675) (lf 1130525562193559572) (lf 10403094675) (lf 10403094675)) (node (lf 7047159881) (lf 7010456384819777716246) (lf 7047159881) (lf 7047159881)) (lf 8389533805) (lf 15436128358)) (node (node (lf 1810573) (lf 1130525563267301412) (lf 1810573) (lf 1810573)) (node (lf 8781650092566125265038) (lf 936833390257569818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7986667575) (lf 17046683694)) (node (node (lf 7046832169) (lf 6051198665889813790732) (lf 7046832169) (lf 7046832169)) (node (lf 103972048106303450790821912) (lf 8191345251910836518950) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195173) (lf 1026932872743518284))) (node (node (node (lf 13624270987) (lf 1022413881831981068) (lf 13624270987) (lf 13624270987)) (node (lf 1564849) (lf 8191147080333092323342) (lf 1564849) (lf 1564849)) (lf 108203214782563847118798886) (lf 3285391)) (node (node (lf 954846693886673028) (lf 972859989528608790) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 51132458688581) (lf 8560009908611962896406) (lf 51132458688581) (lf 51132458688581)) (lf 7449927759) (lf 100059182432300)) (node (node (lf 6375563279) (lf 1022431476434206768) (lf 6375563279) (lf 6375563279)) (node (lf 6107619411) (lf 7674584212968361459744) (lf 6107619411) (lf 6107619411)) (lf 8389501021) (lf 917556)) (node (node (lf 34637904994343) (lf 8117288045344570212364) (lf 34637904994343) (lf 34637904994343)) (node (lf 104576584825608357357961242) (lf 8560289146082511536176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473717) (lf 117661971955796))))) (node (node (node (node (node (lf 548871) (lf 14227996756) (lf 548871) (lf 548871)) (node (lf 91277957943850287122169870) (lf 8117360102938608271372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610245066907) (lf 1044939574134423608) (lf 122610245066907) (lf 122610245066907)) (lf 3211577)) (node (node (lf 9887652990688889487364) (lf 1022431474018287628) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1597507) (lf 999877188910514190) (lf 1597507) (lf 1597507)) (lf 1071983720075411622) (lf 3359091)) (node (node (lf 84023517546404981246148614) (lf 1022405086678351898) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 51132727140365) (lf 7674593214670058078230) (lf 51132727140365) (lf 51132727140365)) (lf 17114718439) (lf 8321925164)) (node (node (lf 6375858191) (lf 1022439173015715888) (lf 6375858191) (lf 6375858191)) (node (lf 14698602707) (lf 7010510433512864399392) (lf 14698602707) (lf 14698602707)) (lf 140203773386943) (lf 139646433361972))) (node (node (node (lf 1597603) (lf 126458467762266) (lf 1597603) (lf 1597603)) (node (lf 11363716797751741530148) (lf 5903633721598635327502) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 14832853205) (lf 3342661)) (node (node (lf 1187857) (lf 1022424877082640398) (lf 1187857) (lf 1187857)) (node (lf 125907840311491) (lf 7010438369321756573716) (lf 125907840311491) (lf 125907840311491)) (lf 136355080077480) (lf 3383707)) (node (node (lf 10268893333) (lf 1044959918455324698) (lf 10268893333) (lf 10268893333)) (node (lf 8117504253868195217548) (lf 7305793441184017317910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987) (lf 917548)) (node (node (lf 55528894341157) (lf 1130525565012131902) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510330671253) (lf 8191210140623480274976) (lf 121510330671253) (lf 121510330671253)) (lf 3227913) (lf 13690830906))) (node (node (node (lf 1368199) (lf 1015920) (lf 1368199) (lf 1368199)) (node (lf 104465886920854) (lf 7010456380421731205134) (lf 104465886920854) (lf 104465886920854)) (lf 140202699579599) (lf 3473751)) (node (node (lf 11879456909) (lf 1022407285298987028) (lf 11879456909) (lf 11879456909)) (node (lf 1035945575865442438) (lf 8191147083631627206676) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1958115) (lf 13691314252)) (node (node (lf 1269901) (lf 1130525562998865952) (lf 1269901) (lf 1269901)) (node (lf 131406606508239) (lf 8560009910810986151962) (lf 131406606508239) (lf 131406606508239)) (lf 7852564533) (lf 1144027563506122798)) (node (node (lf 8486322021408760414342) (lf 1044959922616074328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 122610110881943) (lf 8191345250811324891172) (lf 122610110881943) (lf 122610110881943)) (lf 3277077) (lf 927853680941187148))) (node (node (node (lf 756688309946728580) (lf 124807724097604) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 4228341815) (lf 6493992582353198022670) (lf 4228341815) (lf 4228341815)) (lf 107598678076771388835266596) (lf 3457381)) (node (node (lf 14161207443) (lf 1022407285433204758) (lf 14161207443) (lf 14161207443)) (node (lf 6107553867) (lf 8191048005539336503318) (lf 6107553867) (lf 6107553867)) (lf 7315693613) (lf 16643981317)) (node (node (lf 6375612443) (lf 1022425978204897318) (lf 6375612443) (lf 6375612443)) (node (lf 12396576851988690042896) (lf 7674737332057157451802) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712007896) (lf 13690830900)) (node (node (lf 11879653541) (lf 6493929530858903093260) (lf 11879653541) (lf 11879653541)) (node (lf 136354006221012) (lf 7969849220534656024624) (lf 136354006221012) (lf 136354006221012)) (lf 3391789) (lf 116562057658446)))) (node (node (node (node (lf 286739) (lf 1144030862041284692) (lf 286739) (lf 286739)) (node (lf 62125695688749) (lf 8191237151226128269324) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029609626) (lf 8191246185913173721150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035)) (node (node (lf 13758505101) (lf 1044959917515800588) (lf 13758505101) (lf 13758505101)) (node (lf 14161584323) (lf 8117423154432903200782) (lf 14161584323) (lf 14161584323)) (lf 66528037642343) (lf 3506547)) (node (node (lf 963870386017198214) (lf 1022413882771505178) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 114912724082829) (lf 7674638250666331865110) (lf 114912724082829) (lf 114912724082829)) (lf 7584194609) (lf 12214255660)) (node (node (lf 1318945) (lf 124807723647032) (lf 1318945) (lf 1318945)) (node (lf 14698569875) (lf 7231916398394055458848) (lf 14698569875) (lf 14698569875)) (lf 1148555359906676926) (lf 100063880101942))) (node (node (node (lf 303109) (lf 139652607492186) (lf 303109) (lf 303109)) (node (lf 34638441930775) (lf 675618013189423118) (lf 34638441930775) (lf 34638441930775)) (lf 1826911) (lf 3293511)) (node (node (lf 5435957263) (lf 1022435872199081998) (lf 5435957263) (lf 5435957263)) (node (lf 1026932878448541828) (lf 6493947549655459119124) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 909411) (lf 3539327)) (node (node (lf 14563942553) (lf 1130500274231050272) (lf 14563942553) (lf 14563942553)) (node (lf 8707854109071898083468) (lf 8117504223624242528278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056371) (lf 139646433361964)) (node (node (lf 92370051022980) (lf 1022438074846249028) (lf 92370051022980) (lf 92370051022980)) (node (lf 990909030104334484) (lf 8117450185926272122912) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178765) (lf 119854284357690))) (node (node (node (lf 598033) (lf 17046683772) (lf 598033) (lf 598033)) (node (lf 66524279136309) (lf 8117261024846317568014) (lf 66524279136309) (lf 66524279136309)) (lf 139652943757518) (lf 3359067)) (node (node (lf 7674638256168252850316) (lf 137998641856532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 5973286983) (lf 7674728321559367811092) (lf 5973286983) (lf 5973286983)) (lf 1859787) (lf 14228185172)) (node (node (lf 1319061) (lf 124805576065060) (lf 1319061) (lf 1319061)) (node (lf 122609439694991) (lf 792718200571035674) (lf 122609439694991) (lf 122609439694991)) (lf 8121147479) (lf 14630469678)) (node (node (lf 3288670247) (lf 5534662810227242549260) (lf 3288670247) (lf 3288670247)) (node (lf 999917878962176150) (lf 8560081975002093977638) (lf 999917878962176150) (lf 999917878962176150)) (lf 3227927) (lf 125358016593996))) (node (node (node (lf 1812062219) (lf 1022398488668962828) (lf 1812062219) (lf 1812062219)) (node (lf 8523341883) (lf 8560027918612425900046) (lf 8523341883) (lf 8523341883)) (lf 1062977070778040516) (lf 3457383)) (node (node (lf 1220629) (lf 1130500273559961622) (lf 1220629) (lf 1220629)) (node (lf 13758980291) (lf 720658407509721110) (lf 13758980291) (lf 13758980291)) (lf 15906668748) (lf 17046741118)) (node (node (lf 4228128783) (lf 1022439172344627238) (lf 4228128783) (lf 4228128783)) (node (lf 114912791199888) (lf 8560226083593100328986) (lf 114912791199888) (lf 114912791199888)) (lf 1024123) (lf 1026937269984591924)) (node (node (lf 3959791659) (lf 8191029985643268849676) (lf 3959791659) (lf 3959791659)) (node (lf 136354006204568) (lf 8117450194722365145136) (lf 136354006204568) (lf 136354006204568)) (lf 3359023) (lf 119860592590926)))) (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 5534689832924518449166) (lf 1466419) (lf 1466419)) (node (lf 51133398294605) (lf 8560262132181328658494) (lf 51133398294605) (lf 51133398294605)) (lf 3506491)) (node (node (lf 3154239499) (lf 1130488178395004942) (lf 3154239499) (lf 3154239499)) (node (lf 1613893) (lf 8560226076996030562318) (lf 1613893) (lf 1613893)) (lf 108807751456828358694338600) (lf 3187075)) (node (node (lf 2214797335) (lf 1130511268944838682) (lf 2214797335) (lf 2214797335)) (node (lf 130306155323589) (lf 936831191234314262) (lf 130306155323589) (lf 130306155323589)) (lf 111225344864161882050265136) (lf 13690830892)) (node (node (lf 11208532131) (lf 124809334456376) (lf 11208532131) (lf 11208532131)) (node (lf 48933972254741) (lf 8191147090228696973344) (lf 48933972254741) (lf 48933972254741)) (lf 8389599345) (lf 125356540198966))) (node (node (node (lf 1351813) (lf 136354743648356) (lf 1351813) (lf 1351813)) (node (lf 93696104730989123407855638) (lf 7674521152677973508110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376087631) (lf 3408207)) (node (node (lf 3288604689) (lf 1130525561790906382) (lf 3288604689) (lf 3288604689)) (node (lf 1630279) (lf 720657307998093332) (lf 1630279) (lf 1630279)) (lf 811051) (lf 1089588)) (node (node (lf 14698111123) (lf 1130511269347491872) (lf 14698111123) (lf 14698111123)) (node (lf 52232104501263) (lf 8560289131788860375062) (lf 52232104501263) (lf 52232104501263)) (lf 137454121795762) (lf 918834384642424878)) (node (node (lf 125355601207428) (lf 1022438074980466758) (lf 125355601207428) (lf 125355601207428)) (node (lf 47834326425623) (lf 8560226086891635212320) (lf 47834326425623) (lf 47834326425623)) (lf 3293453) (lf 16643981370))) (node (node (node (lf 1187975) (lf 125352647983204) (lf 1187975) (lf 1187975)) (node (lf 11511308765289616048152) (lf 720654009463209998) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1876195) (lf 3490139)) (node (node (lf 3422724115) (lf 1022431474555158548) (lf 3422724115) (lf 3422724115)) (node (lf 7047028805) (lf 6051225692985136201750) (lf 7047028805) (lf 7047028805)) (lf 9224444023323630321834) (lf 14630838362)) (node (node (lf 1220749) (lf 1022431475628900388) (lf 1220749) (lf 1220749)) (node (lf 8191291231262545068174) (lf 8117360110635189665818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800631) (lf 917550)) (node (node (lf 3825541157) (lf 7674485122781442850828) (lf 3825541157) (lf 3825541157)) (node (lf 48934106603593) (lf 7674701309857208188966) (lf 48934106603593) (lf 48934106603593)) (lf 3244321) (lf 13691224140))) (node (node (node (lf 13624254603) (lf 1130491476795719692) (lf 13624254603) (lf 13624254603)) (node (lf 8523341871) (lf 7010555459613533536270) (lf 8523341871) (lf 8523341871)) (lf 1892455) (lf 3391851)) (node (node (lf 10182981059645284720644) (lf 1022425977131155478) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 14698504387) (lf 7674566193072293806102) (lf 14698504387) (lf 14698504387)) (lf 7584211023) (lf 1144040758115811430)) (node (node (lf 4228079639) (lf 1022424879364341808) (lf 4228079639) (lf 4228079639)) (node (lf 1728595) (lf 6493992592248802672672) (lf 1728595) (lf 1728595)) (lf 2089211) (lf 1144034160575987764)) (node (node (lf 11068532859376786292772) (lf 6493974566855176880140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133398278219) (lf 8117504237917893689392) (lf 51133398278219) (lf 51133398278219)) (lf 3244337) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 139652339056726) (lf 1335435) (lf 1335435)) (node (lf 12282388643) (lf 7010429358823966933006) (lf 12282388643) (lf 12282388643)) (node (lf 1567303803656110156) (lf 8191345268403510935620) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3178821)) (node (node (lf 79174434898054) (lf 1022408384407977998) (lf 79174434898054) (lf 79174434898054)) (node (lf 97926090784102505085681668) (lf 5682272796012252938260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136355080093924) (lf 3441021)) (node (node (lf 3825410069) (lf 1130517866014703642) (lf 3825410069) (lf 3825410069)) (node (lf 130306155323533) (lf 7674701301061115166742) (lf 130306155323533) (lf 130306155323533)) (lf 974947) (lf 14362001452)) (node (node (lf 12013854883) (lf 1022424880303865918) (lf 12013854883) (lf 12013854883)) (node (lf 119311307530389) (lf 990879885126205472) (lf 119311307530389) (lf 119311307530389)) (lf 3547567) (lf 139650191573046))) (node (node (node (lf 319495) (lf 136354877866086) (lf 319495) (lf 319495)) (node (lf 105015642742935) (lf 5903651735997144842254) (lf 105015642742935) (lf 105015642742935)) (lf 8523604047) (lf 3244369)) (node (node (lf 10805715087) (lf 1022401787740766228) (lf 10805715087) (lf 10805715087)) (node (lf 127008023109831) (lf 7231862348601457147924) (lf 127008023109831) (lf 127008023109831)) (lf 1941731) (lf 12214919222)) (node (node (lf 10805797005) (lf 1022435873407041568) (lf 10805797005) (lf 10805797005)) (node (lf 114912858300615) (lf 7305631313796454940698) (lf 114912858300615) (lf 114912858300615)) (lf 8389566565) (lf 13690830894)) (node (node (lf 88858040197222780681601030) (lf 1130524466708447312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103367511432038389123694614) (lf 8117360116132747804708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244303) (lf 8322416698))) (node (node (node (lf 1384581) (lf 1117019159747559526) (lf 1384581) (lf 1384581)) (node (lf 11585104749883086422042) (lf 7674566188674247294990) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1876069) (lf 3318163)) (node (node (lf 12013707411) (lf 1044959918052671508) (lf 12013707411) (lf 12013707411)) (node (lf 1663051) (lf 7231817313704694988822) (lf 1663051) (lf 1663051)) (lf 7584194637) (lf 15436144742)) (node (node (lf 990879889287708812) (lf 1044959919126413348) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8781650092016033906830) (lf 990876586591322138) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929) (lf 139646433361966)) (node (node (lf 7046897705) (lf 7231790286609372577804) (lf 7046897705) (lf 7046897705)) (node (lf 136903762043093) (lf 936845484885475376) (lf 136903762043093) (lf 136903762043093)) (lf 3227941) (lf 9150611993433217990732))) (node (node (node (lf 11476885643) (lf 124803965452300) (lf 11476885643) (lf 11476885643)) (node (lf 1564833) (lf 8560081961807954444302) (lf 1564833) (lf 1564833)) (lf 108203214782563297027211302) (lf 3375473)) (node (node (lf 1237015) (lf 1022435872735952918) (lf 1237015) (lf 1237015)) (node (lf 42336231399437) (lf 7674584207470803320854) (lf 42336231399437) (lf 42336231399437)) (lf 7449927727) (lf 3892740140)) (node (node (lf 6375858203) (lf 936845487771353136) (lf 6375858203) (lf 6375858203)) (node (lf 14430150867) (lf 8117306070738196004896) (lf 14430150867) (lf 14430150867)) (lf 14020088513050675347548) (lf 16643981364)) (node (node (lf 26941189316623) (lf 8191075021639542636556) (lf 26941189316623) (lf 26941189316623)) (node (lf 104576584825608357357895706) (lf 936853181466918968) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408183) (lf 119860995244116))))) (node (node (node (node (node (lf 155659) (lf 136353669906516) (lf 155659) (lf 155659)) (node (lf 91277957943850287122137102) (lf 8560081960708442816524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610245001371) (lf 999920069864292408) (lf 122610245001371) (lf 122610245001371)) (lf 3227961)) (node (node (lf 9887797105876965343236) (lf 1022435872064864268) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4765294659) (lf 1044913185855307790) (lf 4765294659) (lf 4765294659)) (lf 1908841) (lf 3391859)) (node (node (lf 118209782145171) (lf 1130491477735243802) (lf 118209782145171) (lf 118209782145171)) (node (lf 51132458639373) (lf 792716001547780118) (lf 51132458639373) (lf 51132458639373)) (lf 16040911055) (lf 139646432870444)) (node (node (lf 10551960982613844508694) (lf 1130525564072607792) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14430134467) (lf 7674593220167616217120) (lf 14430134467) (lf 14430134467)) (lf 140204511707358) (lf 136347764326452))) (node (node (node (lf 7158066364012550996100) (lf 14630649946) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716796102272647188) (lf 6051207674188580175886) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 14832853197) (lf 3162439)) (node (node (lf 1140973581) (lf 1022425976594284558) (lf 1140973581) (lf 1140973581)) (node (lf 125908377182403) (lf 7674521155976508391444) (lf 125908377182403) (lf 125908377182403)) (lf 893027) (lf 3408255)) (node (node (lf 10805780631) (lf 1022407286104293408) (lf 10805780631) (lf 10805780631)) (node (lf 8707800064226900869260) (lf 7674728322658879438870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111830139851395718072385586) (lf 16643981356)) (node (node (lf 88253503491431971867082756) (lf 1022425980218163268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 990910679573217476) (lf 8560145022098342395936) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260681) (lf 13825065018))) (node (node (node (lf 1630343) (lf 17046683760) (lf 1630343) (lf 1630343)) (node (lf 855784546461073558) (lf 7231817309306648477710) (lf 855784546461073558) (lf 855784546461073558)) (lf 122610177982670) (lf 3490135)) (node (node (lf 14026940557) (lf 1022408384810631188) (lf 14026940557) (lf 14026940557)) (node (lf 8486466157489704943750) (lf 8560081965106489327636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056431) (lf 13825515598)) (node (node (lf 14832328845) (lf 1044959918857977888) (lf 14832328845) (lf 14832328845)) (node (lf 122609573945487) (lf 6493992588950267789338) (lf 122609573945487) (lf 122609573945487)) (lf 7852433461) (lf 14227767342)) (node (node (lf 1035927981061849222) (lf 1130525567025397852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311441649815) (lf 792724797640802342) (lf 119311441649815) (lf 119311441649815)) (lf 3293461) (lf 116561923440716))) (node (node (node (lf 1138699) (lf 124808529403984) (lf 1138699) (lf 1138699)) (node (lf 69823216705591) (lf 7010501416418004992014) (lf 69823216705591) (lf 69823216705591)) (lf 130307766132933) (lf 3539301)) (node (node (lf 12013756563) (lf 1022408384944848918) (lf 12013756563) (lf 12013756563)) (node (lf 5302214667) (lf 8559982887014198624278) (lf 5302214667) (lf 5302214667)) (lf 8389501005) (lf 16643981319)) (node (node (lf 2214780943) (lf 1022431475763118118) (lf 2214780943) (lf 2214780943)) (node (lf 12396716465226405969936) (lf 8191246166121964421146) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2040040) (lf 13825065012)) (node (node (lf 15637749925) (lf 7231799293808627335180) (lf 15637749925) (lf 15637749925)) (node (lf 119311374647448) (lf 8117423173124600873008) (lf 119311374647448) (lf 119311374647448)) (lf 3440941) (lf 954876378217087054)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144030862041382996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695672337) (lf 8191291194421656813580) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224362949183415074970) (lf 8117504245614475083838) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391803)) (node (node (lf 918813498284261508) (lf 1022398488803180558) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 13624729795) (lf 8191210130727875624974) (lf 13624729795) (lf 13624729795)) (lf 62129454243913) (lf 3539315)) (node (node (lf 963870385950048390) (lf 1130500273828397082) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 121509793849541) (lf 8117360108436166410262) (lf 121509793849541) (lf 121509793849541)) (lf 7584161873) (lf 475180)) (node (node (lf 158331889188880) (lf 124807857881144) (lf 158331889188880) (lf 158331889188880)) (node (lf 8043744303020015894674) (lf 7305703374689027883040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523849849) (lf 112162400469046))) (node (node (node (lf 565253) (lf 1144034160576266330) (lf 565253) (lf 565253)) (node (lf 31339772698647) (lf 7010438366023221690382) (lf 31339772698647) (lf 31339772698647)) (lf 69825364451415) (lf 3342663)) (node (node (lf 2214731789) (lf 1022438071222370318) (lf 2214731789) (lf 2214731789)) (node (lf 1026937276495052932) (lf 7674539170375017906196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 909387) (lf 3490021383)) (node (node (lf 1269787) (lf 124805307629600) (lf 1269787) (lf 1269787)) (node (lf 1695823) (lf 8191291199919214952470) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 139646433460268)) (node (node (lf 1026913085091496068) (lf 1022439174357893188) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 990910679573102740) (lf 7674737335355692335136) (lf 990910679573102740) (lf 990910679573102740)) (lf 3195149) (lf 119855089664058))) (node (node (node (lf 598041) (lf 9150621013826612281444) (lf 598041) (lf 598041)) (node (lf 11511025036863824265240) (lf 8191048001141289992206) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1859683) (lf 3391835)) (node (node (lf 1204243) (lf 1022421578950361108) (lf 1204243) (lf 1204243)) (node (lf 7047028807) (lf 8560226080294565445652) (lf 7047028807) (lf 7047028807)) (lf 1859755) (lf 14362386518)) (node (node (lf 14832378005) (lf 1022421580024102948) (lf 14832378005) (lf 14832378005)) (node (lf 122609439662223) (lf 7010555466210603302938) (lf 122609439662223) (lf 122609439662223)) (lf 8121147447) (lf 119854284357678)) (node (node (lf 3825541159) (lf 5682236762817187397644) (lf 3825541159) (lf 3825541159)) (node (lf 972895731106496662) (lf 936839987327336486) (lf 972895731106496662) (lf 972895731106496662)) (lf 3408159) (lf 126457528238156))) (node (node (node (lf 9597722763) (lf 1022399588180606988) (lf 9597722763) (lf 9597722763)) (node (lf 4228309039) (lf 747675607227482126) (lf 4228309039) (lf 4228309039)) (lf 1062977070778040484) (lf 3539303)) (node (node (lf 10182836929063844724740) (lf 124804636540950) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14698520779) (lf 7010483406417541988374) (lf 14698520779) (lf 14698520779)) (lf 1957999) (lf 17046757502)) (node (node (lf 6375612431) (lf 1044959919260631078) (lf 6375612431) (lf 6375612431)) (node (lf 114912791199888) (lf 8191345245313766752282) (lf 114912791199888) (lf 114912791199888)) (lf 1040507) (lf 14362001460)) (node (node (lf 3959808043) (lf 5903651734897633214476) (lf 3959808043) (lf 3959808043)) (node (lf 1794139) (lf 8191237171017337569328) (lf 1794139) (lf 1794139)) (lf 3440943) (lf 9371927887421373104206)))) (node (node (node (node (lf 1204359) (lf 14362214486) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 5682263785514463297550) (lf 3691421747) (lf 3691421747)) (node (lf 68725718605909) (lf 8191345265104976052286) (lf 68725718605909) (lf 68725718605909)) (lf 3522875)) (node (node (lf 5301985295) (lf 1022405085873045518) (lf 5301985295) (lf 5301985295)) (node (lf 46734412161093) (lf 8191345238716696985614) (lf 46734412161093) (lf 46734412161093)) (lf 136904835916005) (lf 3219847)) (node (node (lf 3825410071) (lf 1022425977399590938) (lf 3825410071) (lf 3825410071)) (node (lf 114912724033677) (lf 990874387568066582) (lf 114912724033677) (lf 114912724033677)) (lf 958563) (lf 1035940071326973996)) (node (node (lf 11476967587) (lf 124809468690488) (lf 11476967587) (lf 11476967587)) (node (lf 51132995510293) (lf 8560081971703559094304) (lf 51132995510293) (lf 51132995510293)) (lf 3162371) (lf 12214730806))) (node (node (node (lf 1613957) (lf 15301836900) (lf 1613957) (lf 1613957)) (node (lf 93696104730988573316399126) (lf 8117243010447808053262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8523604059) (lf 3457359)) (node (node (lf 5436088337) (lf 1044959917650018318) (lf 5436088337) (lf 5436088337)) (node (lf 56630687948871) (lf 7010483405318030360596) (lf 56630687948871) (lf 56630687948871)) (lf 614443) (lf 425991)) (node (node (lf 14698111115) (lf 1022425977802244128) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929465414) (lf 6493974574551758274586) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389599349) (lf 12214255662)) (node (node (lf 1368103) (lf 1022439174492110918) (lf 1368103) (lf 1368103)) (node (lf 52232641372183) (lf 8191345248612301635616) (lf 52232641372183) (lf 52232641372183)) (lf 3326221) (lf 1015866))) (node (node (node (lf 1253511) (lf 1117018060235931748) (lf 1253511) (lf 1253511)) (node (lf 11585104751532957909034) (lf 7010483402019495477262) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1892579) (lf 3539291)) (node (node (lf 5570207763) (lf 1022438071625023508) (lf 5570207763) (lf 5570207763)) (node (lf 5973352521) (lf 6493947550754970746902) (lf 5973352521) (lf 5973352521)) (lf 1941613) (lf 15301910628)) (node (node (lf 14832279693) (lf 1022438072698765348) (lf 14832279693) (lf 14832279693)) (node (lf 8781587041621250719886) (lf 8191147086930162090010) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986798679) (lf 16643981358)) (node (node (lf 7046766629) (lf 8190993956846249820172) (lf 7046766629) (lf 7046766629)) (node (lf 66526426882133) (lf 8117423167627042734118) (lf 66526426882133) (lf 66526426882133)) (lf 3277089) (lf 139651667968076))) (node (node (node (lf 10403045515) (lf 1022407284762116108) (lf 10403045515) (lf 10403045515)) (node (lf 17114325175) (lf 7674638246268285353998) (lf 17114325175) (lf 17114325175)) (lf 57731273252903) (lf 3457387)) (node (node (lf 14295408787) (lf 1022431474689376278) (lf 14295408787) (lf 14295408787)) (node (lf 14698504331) (lf 8117288050842128351254) (lf 14698504331) (lf 14698504331)) (lf 7584210991) (lf 3490037804)) (node (node (lf 6375563287) (lf 1022425978875985968) (lf 6375563287) (lf 6375563287)) (node (lf 5839167571) (lf 738678303577374752) (lf 5839167571) (lf 5839167571)) (lf 2056411) (lf 15301640244)) (node (node (lf 11068532859376786292748) (lf 7231844329804901122060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51133398278171) (lf 8191291214212866113584) (lf 51133398278171) (lf 51133398278171)) (lf 3260721) (lf 13825441870)))) (node (node (node (node (lf 1597579) (lf 1035945570361720918) (lf 1597579) (lf 1597579)) (node (lf 12282388627) (lf 7674512145478718750734) (lf 12282388627) (lf 12282388627)) (node (lf 1567320846287716428) (lf 8191345275000580702288) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3195205)) (node (node (lf 927820697673220230) (lf 1022413881966198798) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97926681079912863791333380) (lf 5903633724897170210836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541542568) (lf 3473789)) (node (node (lf 3825475609) (lf 1022435873004388378) (lf 3825475609) (lf 3825475609)) (node (lf 130306960629957) (lf 8117423158830949711894) (lf 130306960629957) (lf 130306960629957)) (lf 974931) (lf 14630469676)) (node (node (lf 12013887651) (lf 1022425979815510078) (lf 12013887651) (lf 12013887651)) (node (lf 121510599237829) (lf 999887084515164192) (lf 121510599237829) (lf 121510599237829)) (lf 3383707) (lf 8486529194683838267446))) (node (node (node (lf 581639) (lf 15436054630) (lf 581639) (lf 581639)) (node (lf 104465887019174) (lf 6051225688587089690638) (lf 104465887019174) (lf 104465887019174)) (lf 122610245099727) (lf 3342673)) (node (node (lf 11879456911) (lf 1130488178797658132) (lf 11879456911) (lf 11879456911)) (node (lf 963883583311200390) (lf 8117306064141126238228) (lf 963883583311200390) (lf 963883583311200390)) (lf 2056429) (lf 1089594)) (node (node (lf 1319067) (lf 1022438072430329888) (lf 1319067) (lf 1319067)) (node (lf 114912858300559) (lf 7674566195271317061658) (lf 114912858300559) (lf 114912858300559)) (lf 8389566549) (lf 112157702848558)) (node (node (lf 88859811120682653817520134) (lf 1022439175163199568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122610110882003) (lf 8191147092427720228900) (lf 122610110882003) (lf 122610110882003)) (lf 3178773) (lf 139646433361978))) (node (node (node (lf 1253521) (lf 9372063008604333998182) (lf 1253521) (lf 1253521)) (node (lf 94905178124557991190806554) (lf 8117288046444081840142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 57731139018789) (lf 3514795)) (node (node (lf 14161191059) (lf 1022401787874983958) (lf 14161191059) (lf 14161191059)) (node (lf 5302231115) (lf 7305604289999667413014) (lf 5302231115) (lf 5302231115)) (lf 7584194605) (lf 1089648)) (node (node (lf 2214813719) (lf 1022413883576811558) (lf 2214813719) (lf 2214813719)) (node (lf 1712209) (lf 8117423161029972967450) (lf 1712209) (lf 1712209)) (lf 8121032793) (lf 139646433460270)) (node (node (lf 11342766245) (lf 8191020978444014092300) (lf 11342766245) (lf 11342766245)) (node (lf 119311441764505) (lf 990888681219227696) (lf 119311441764505) (lf 119311441764505)) (lf 3309861) (lf 1026932873548824652))) (node (node (node (lf 13624369291) (lf 1022421578413490188) (lf 13624369291) (lf 13624369291)) (node (lf 12819243169) (lf 855761998687174670) (lf 12819243169) (lf 12819243169)) (lf 1071984270166999238) (lf 3408241)) (node (node (lf 5838675991) (lf 1022438071759241238) (lf 5838675991) (lf 5838675991)) (node (lf 51132458688525) (lf 8191093041535610290198) (lf 51132458688525) (lf 51132458688525)) (lf 8523735119) (lf 426028)) (node (node (lf 4228046863) (lf 1022435874480783408) (lf 4228046863) (lf 4228046863)) (node (lf 14698586323) (lf 8191093047033168429088) (lf 14698586323) (lf 14698586323)) (lf 2089087) (lf 1015860)) (node (node (lf 34637904994319) (lf 8191093036038052151308) (lf 34637904994319) (lf 34637904994319)) (node (lf 104576584816600607743361050) (lf 972881979022753848) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424567) (lf 8412697198885266473044))))))
set_option maxRecDepth 524288 in
private def p19889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ca2fbc67b0bed188634886208b9b1a442e645c38d22170a30dc6910c55180e30d86028bd7186c2f546478cbe191a2e8c65f0ba1198e34186768bf31a4c2fc465b8d26198a30cc6190cb5189630c86248c7f186431f462f8c3218ba32ec65d0ce1178e32e85e28bbf19742ef46598d2e196230fc6970c3d0ba634a82e8801f1a5400745278d1e149a33cc68d0a4d18c634585268b571a1429344b98cf212e2174c63105d1014e2d580528b5316a402945a38b46014a2d0c5a100a5095e2b9825684bf15cc12f42598ae6096212ec57304b915f62b6857c8b0715bc2c144018ae210021fcc57107f10fee2b883fa87ff15c41ff446388a2118a19ec047067932f60208cbc98af010c62b4cc383be0702339c4550ce51c16019870498b3011c62c4c678086319a06fc57701bd183e061860e838701140e141c5808a07120e3c045038d0b0e02382c28583011c16042bf808e0afa162c0470589162e2ba858a8b1315d42c445878aea161a2c6c5750b1910362bb840c881715dc20544118aee1042204c5770811103e2bb840e8527116414940a38082028a242c4570909042e021810a821f010c087410d80860432050c04101410276020809c813f010404f408f8062023a07dc03301f50426021810888df1154237447188aa11c2241c4570905120622b848088ff115c23f41ad806a06b20dac035036906c601a81b0836700d40d942ad806e0ab2155c03705550ac601b82b0855f00dc15742b3806e0aca239c45508e51ebe2b687ae905f15b44174c718aee31c263cc57718f11956022865498a300dc628459782661464613400f8b2e003a03dc09d00f201ec26a4cc1858611641488534997f14d407584ce870f0e1c1c48026899f133c266808118c50cf619e828f058132f603d809e8f5f15c42b987ae997713940d281f4905f15c42b7882e997313f42a88582996f11442298850996b0f8c2b4481f8aa2154c40f4c1187ba15a2606c37f0a692cee5bf8abb04462e7a578ca8f18220ccc6064a5994b22bc40b98b3a96832d0457b817314bd32ce22984fd0ab206ec23d4cb1823a316a2f7c5ef040532be228866108c632b624385668bf708940fa85fb0bd31a0c2f44cab85ca30a2616c1ef185918de34186369953088429a4ca78ae607bc1318256994b054c1954665844a199434185fa8bcf198c34985e6994717c43094c6194aa088c50c46498d260dd43244c419882149a103c4fd0ab206ec63082068bdb1a942f64ca1839625ba64ccc9900a50f2e1ee83ca993f1a0c33245a58d2216940294c9d8cc61a4c34e45cb8d2a172a343c69b0d0e149a2e0c6970b81326e41684190fad326664685a2992f17540c74c958ffa106c3e54c938832105c3e34c9190561f5420a880898af04a408445af98ae16ba2ffc6930bfd1a2634986498d12149a322c6910c9116e634a85b888f319b430943b98aae0ee43228478991f18ec646c6970b5d1e360dd878c991703240324c898dae1b64032464b985e17f22d3c0530b4e192a2eec6910bb9321e0608064990b045c09183ba8c2f096c30b8400974704fc0a48ba28c2f185c30d865698ef15d428285888c87156c63b46358d26190a19bc4f506c212e431a83368c73197c31c4c8381960192640c61b0c2d31fe300866d8d0619b263ec5730436099412b4c7b987a1a6223ec45308f931e6266852f081d31de081823698eb0adc23c4c7385d60c8a638c2ef06fe108c2074c6f8b4e014a636c5d50c0f1a44303467583ce128a31ac6750d3618d2305c65d0c1531ae1bd83ba8cef19dc25c4c6985520c8a326c6a50c99319e070810e87070e041c18026857b0af41ae835301820272632c4570a0e0af4242467383c6077c237465588ae116c0e1459f8b3e19cc25c459b8b361952327c69b0c9d16662cc864e98c7116422d80268c671a0c31945f386f210541fc459d8b3a17ca630c47b0bdf17bc335c6930cd530ae61584b888fb0adc23e46458cda1a0c3224c5f83de086c12f4bfb8a26143c5fd4c5d8c9a1a9434c45f18d0617c2383c0a30142006c02f810a8e0b036407d41c1808a0702381c7030e0e16443824c5b84a6014c30485a78cf6169a62cc28905810c4601b80750622023a0d7c03503be06ba62bc6970ba5037e1c2840a81bb037c06e853498ab0efc29a4c5381d20e6c202838e835f06540d74c5188aa11641564ba997520b2c1648baa97532ebc1688ba8989f13ac24f434b926e0b2c49d42c7858e0b14161834105120c8a163c34b058d31361a083709897011c0324bb58a22144c5da4c4988ae189e2ba85348bb71a5c2ed460f818a031c5c8460d8d2a189a2e7c25f0316146e307869b0b9d0ff62b6851907fa0964326851b0b3e1a642be45198ada183430a859f0b361a6432a83fb07fa1464254857c831309a404b8188988f15bc2aa82730b053116622857d0d32167c306868504ae12d42934c45894e12ac621c52704ae310634486930c2130fe02f83e6987b1a9430645998b321a9a612cc2508211196228854509ca1192236c45508d930ee2bb82ef081d30e6099825e986f15dc1c2843f05e6102261ac577070a10fc179841098671154154847298631a9c617c69b0c1d30b610c825688cb06942324c2b8d3619d2614c57106f2105c1fc4c278ae204cc12d46a38d4a1a8a612c38b071a009a163c28f058d) (ReplayFast.packedGroup 6 0x324c6484dfd81a637ee1cb8624861b031c1868075011d37e6069822301dd37de09483c5021516a601e85a90c16093a6fac34d1979315e0708c569be7072c0c981a89be30df41ee83aa9bdf01dc6314ded808601146a24de1815222a23b4c4770ed11f8e24487e29bbf377c4d882d1138532866f08ca112b937ae05d8de980de02726f3c0af1bcb01ac0424de388aa116c6a14de183ae07444a44ddf85b20b544d44ddd815e02dc4424ddb8b4a168c2d88d578b82355a6eccdd9131207344b74dd983b607444af4dd78cc6184c12e4dd583fa22da418c9111062124441d49118916123441949099222242411188bc9ba7117c4994dd1807e00ec47a4dcf8a5e115c22c83cf079a0d041604dcd9b9a157c2b089929b9b266c2b189c49b9712dc1ff4dc988aa116c6e3c1e7036137161a38d469b87115422c839f055d370622b845907860b0a6dfc313055936be0198dae9b7b12246ddc95d11ba088c4cd4db98446255a6dbc0c7062e0dca36dc45508ae016424f46d788aa115c02e8031093e133422a8457006e1b6c36b86df0656122436189c9111a0c1c4d84d71818e35c26dac9c30a2626223f4c43d0fd136ce4978927044623026d8c1e1038536be06d807118c536b622a84571b57018c24f4da98cae320412c4da781960dc22d3c137026a009a1ecc5a707b136960ce82209b470a241574705824a1c126d0c195035933462428cd108fd367e23981e708d9367617784089b370eac19083a88d0b114c3424d998882163264bc5a5192d365e0e1823e8c63198c3184d9583ce06d26c9c2b7077136460f682569b1f13ac191832b08da031c24d80649b1b0aa41d6466f870a3392301ccb3037619bc3018236999f126466784849b17361c094810b18ae08ee1e0823b0a69094638d871f082e1ca2079c36b06e603041ae4051809e01441288d7d01e5362611181a69b0f039407185349b0b12ec26483269b07121424f432d865a13041924d8181de35fe1278d7d8c16171a312c2c9050e03c4312829c9aa302dc31e8365065e351a1adcd510b450406080835a9af714142c64d79894635de03183ea9aeb0e6429a4d7380be0faa6b8c31b06e535be06383709adb358c1b94c5f85de317a6b5c4bb09920ca26b4c4290751189631285c8994b132425d81511949359e03083709acb0b3c2d24d63861a0c7426a40498326012402585e30c16177c0df8251091606a26b0c39b0a6934fe05d8d3e9abf11ac1574d5d81ce14d26adc0d101e135660cc81b08b6b013c0268051034e177c2e385b51aaf03bc00380849aab0ec41f34d5381a603c26a8c5c101e1353e2ef85c69a9b08bc0c981be876f0edc40b8d4b9036164440e4d4980d202626a3c06f0176027a6a2c5310485350e0f281b09a8300dc0324d3f80de023a412c803082e209269ec385079934ee1c785348f27310433b454d8a9e15343c94d39815602a45c84d37816e02b45294d3583de0812699c26903de062428d825a9a6320ec66c88329a5f049c0864d2d817a0282695c50709a934a613a8d278a02160a692c17314ad0eee1bb83ba9a4716cc2e24d218ef620cc0d287249a3f03840854d1d842e08d268dc1eb19f5309e0f78c2688c706942a284629a3312dc12f4d1784321dea68ac54b0d11344e10e81c29a2309a40f786829a1f06941124d0d86f20fea2cec09705be08242ce84b88beb17d4303825487f312cc1fc4d0b8a82331a684c4e70fa1341e27f8c468777040c1eb83ba9a0b04940844d038b1e210a63fc559037632cc63f82329a03210c67fc58f108d0c7e18f84d499fb07b463e4cfb812e140c102467991f619e267cc06307d933de284858898d7040c2ad8c6a99eb086c12c4cf382520432678c2eb088d33be02f837299db017c1f64ceb89d60aba674c1ed04320972673c12d07d533961778427081d338e24c856699c314142c34cdf86fe0e9a66ec1990359336e27684d499b3125c2b342b5856a121266bc289057d19e6323867899ab1414242847f03c61292669c61f053d33460f181c0999f06740e04ccd853a18940294ccb80ee0272664c07701451a561be82a908520e9a271c4e30d29317662e857c998f13a42be4cc586fe108c15483a69973007c04e4caf87c215a2634c4eb18d131d603b809e98bf108c62dc37f0811314e10c825e988b13ac154846c987303040504c2d87860faa612c1d918b530360f281b48e0f07a424f46a585ca0fe234dc0e102111a5e1c284088d2b0a6c230469383de097a348c1e909451686284858686ab02fc050410189920d5207fc2890585003e07f8101001e16822f9c2e10be51a3e2a28cae857b141c15e46178ae6185a19bc2df066d173e2b985ce8d1b15b4622459783da165a03dc04100f50ee622983b88d1715dc612420788a6081a342c55718e90b1e02382c68d0715cc61c456f8ade32e233dc577181919de2b98c2c8ce3010c383465f84c6317a2f9c5710be518ae1df8c5284b715cc12d446188a21182077c02b01dd06a601681a8834f00b40d3429f805e0a7a14ec02f05390a8601782a0810b00a404240878052021a044c0290111041601d810481e700ac0794099807202620dfc03d037d06f601e81bc81eb00ac07a41ab805a06aa078c02b01e10aee01f82ba857300fc15c447b88a611ea2f2c69b0bc916ae35285aa8bc319ec2f045b38cf6)) (q (ReplayFast.packedGroup 6 0x10b441f848d0fee33fc75a881b06ee0f5c6c94cff8d4209dc2c4850918ee39ea350ce9d0d41302e2ca8cfe85bf140c16f859e8d4316543d986a10b2a302c67f4c439346310a605c55d07223ad47598c770eaa0f9440b87f3107609a41eb82b7058a302a350c6a11d3b16542ae82771a0139b61728e9c8d431a84609c5950f651a862ae83910d420f942c78d0d105a207422483d70862304c6b2c2690eb534362c4858b0a12111a350c5950d4209a43aa46a18b1e16543aa85390ef619dc30a8c810b361a84686882d082e04cc2be84a91cd934362c58d65104e10b46864ecd884e3672765c533043e0bd42084ec9854a0a4a763c13705ee1042749c4531d253b161778d5a9a1b32ac68681330f4d39ee3d7853910561edc3bf87f7107e0de410c8e7b1a2a1942761c1330a32309a72dc2e508a6396a760c1e10425309e1348c269d7f1f543fb836110891d9e3b38764843f087410f4ebd89923af23b3c77b06c21d9a36bc45908b631e436b85a69d7b0e1422084109d77356c2648eae9d73025c3fb4e61824a3982408c43b10213ade2c9877a896b15cc61784b48fd310ec3f446a58a023ada2ccc5990d491fb675c843d086e1fb275cc82d086a1fe275bc4ff0e813ad6220858a9d67110c2d04eb1885a3382757c4410b0d12d625a86869d5b059c5394e8b9d160fb2755c50508fd3aa617783289d4f114c27d82e50cc534562298d149d4b133429a4e9b843614fc74d4ea386ee3a0a25ac4b50a46095a74dc3771d35091e07e81b7048d0a7e22f829e9a1b105c6864e6d882e39b2750c2df0cc53a7e04b82089d3b140c3314e9b8ab61a3274cc045008e1212647cc8f06c911ee278848d0a9611ea73dc1331cf53a0e2298e829953008c0128ca89d2f19ac6594e95870a14d2749c4fb0b3d3a4601282a51cc9087e10f80269d1f12dc12d4e698a7239a2746c2af06593a2e03184a49d1334fc0ae4e878c220ffc742c4b30d113a0e2ab86889cd3114c2a58e688caf141424044158ae6194432b8689190212d412f42b1882a0ac230bc1330c2d35462d28d509d032ee4531818115f50e3e1c781389af735ec24e47df89ba13643ef4e7f804604e25cfc0e902712c665ca8b3702ee2baa542ca5f15ee06045db4a55950a2e7c576818114a92a165428b1902de28b255dca9f1576060450c4e7d93fa27440c089e29cf70de421a82e5080139e60b78a2a97bf2d345f083f317bd2176248885c85630de417083fe85170a2c1584e77892e120273ac2ab1cc939ce0af8b9288e311bc238828909d60aaa738c12b01f539be094810a90a712344294e6d86f20ffa735cd9f094611b21c7c01f071d39a62b883790d0d19ce3398e67894611ba732c4731b3e06b2731c5f10c01398606c810a9cbf086c099837b188233d272ece2d0b4e102c206838d05ee009a716c38b05ea10222f7c1bb0bde38b272dc1ef09fa375e2b98dd69c9f07ac65d4e2d891232ca15ac6370be213dc04b8cfb0412144c0db82b50671364610c8d908b3b140c2ce400f8076003a701c11b1c0535b60638d6c866302cc1984e0d859238326c0c11d1b0133060238cc0866f137419b42db85b6393a301c6551c5915662ac86028777156c1dd4e598a0a3342725c11d1c95049e02181269bf304746fc42bb85aa0aea36bc4bd0dad362608d80f09a9307546c44d038b22340a342c4fb0d0934e60538d489a6f02b469c4d09817234da683c4db1a11330e21e8d068cbf15cc32f462b851a18aa0cac19519852a160b3816b15091c6e40284df0e35395e17784270819395601d81190b49394e23681b09ca303041a38c749c9f0774091c1230b49001601786210b4a001414e4e4d817e332a265c4cb09a60d72725c22301e916be2d7818e9c93170470c4e4785f20db266accd5093935f66be80f48bef17dc2eb4e45825a03246a0407f83d2320a03ec07f00fa1352721c0cb1c8307a41094e3f81920dca71ec3dd093938ee11185130ef5322e065836c90270d1c325c0c106d90c2627382e108320c22093c127191508de10d82370c96095a3f7c0bf00f51fae3f787eb086a204a3f7c43908621fba102c4f7040938e6206840f070a113271bc593108938d66758328864b0c9419484eb1b45384e22c8455055d356e1c284410811186e0898d5a8663384c198861a9c6732347134e09857e38241614e2f80d238ba718c49d186713ac6194e2f814e021a714c0f707d9326603580b3193238a26becd7d04a93576111825481d303a46ae4629825a18a2716c0210382087c29a4e2b825a0f9a714c0b30606021a713c06b010d35962228dfe8c3718f431d861b191a359416582b89c4b1094711c37f081d388605e8e1a9c3f0d1c61c4e1d9b0e042a70dc34706e138662e9818e9acb002c0434017807e3592009c013002e019270bc19904413856008801500c9384e165833106c9355e6468d569c23361c6fb4e0f85160ab2706c03f050e3332705c7cd1046106441b4e098a0e12026a9c2c9192d01d608d8d5280e701cc03a84d49c0f0f147004e0582520f141f34e038056063c2e985d50b82169400180f09b43077c6d0435b80560d6a15dc28708ee0aea700c1291a3d18a601880c300c90cfe19f834909a9187e164828705720a7430f86289bff14242c64c9582020bac1a98de91ad5324e22285a09923324c64a8c909927) (q (ReplayFast.packedGroup 6 0x83c41a822684af0ea41d6831102b9083e0c3882905e61fd426484c110321ed410c80ed044e068423784870d0a0a3c41e410f8f6a206408182650452061c41486e70dca0dd41bf838d04ae201c1f2810f11e223ec13d827d07aa23a44708c97041e210a12bc7b503da156c12b42dd8a821df20c3c18710910976045832a830f1ed409987b505ba1e6410d8727108634a427481ed030e168467087f5107a396c3ab41878f6a086c12e86110bfe185432385d10b361b9c372842d07fe1fd4222881904ca0dec2ad8c6b0206190c11a83bd030e062c0e78c85059a02a464b43ff85ca13d423d840085bb1c9c69484e90f6a07b430a859b04ee0ffc3be82190a4a097430982dd0b16162421685091d7a1002292c1330f690ffe69482770f6a07b409986150b361ed474a825d0a4a0ffc1fd82e5085a18da74ace950a311a3629085170a3a148c3464ea183de3a8216fc2df0ead128622b84550941149e2a9852698db31b40c74ed788761fd461b88189dab31dc0e146158eae3b5430a87b50902310276ac7b504321df2147c485051e0afa651c263188606ec6518202906b069441a4ebd85ca1fd2153c2a7075911f627d847c9d2b10b42c54d5b83c60912694c84b0b22210a31bcdff0fe910f6038802687eb15dc74a43b584da10f42c142dd8eae0b7428187f5192618cc1bd881885bb1d5c0f78481082618dc2f885250a420dd42b9866305ba0fd44148633081e356c20487f5025e20642168cfb012e173c1da83390a26210a293c42d1a521d5a12bc21b0ada149c6408257090309a43ab42bd85d60af20cac5051d560654240465384ee162a249c5730ca50a6614c849308c139b61bd81330801194e21a813305ca39b430986531a22149420042df8ae60b7a75bc32302b60c9a758c3bb101507d60fc80b103e93abe60b816d152d3a86134825a9d3710d46554247848e0ef2736c1ef1cd932ae655841718b9105620a8400840b07ac10682048c673acc41444e382062062184c1030b9d0ac609982b10ca6327c319829b09c6143c184474589ea13dc3a24857891a122442b4e91930a144c4df4e87884e30da734c2f30886102271bc2771a19372e1ee844680fb01f45cf4d1d81c2346e03b81389a3303e41d743cd86fa0f741e64d158336070267ec637067530a614a80ed07591f7e068835a853f0b5414f466589d63a42271c54309c5194626d87de88c7139423145a9805a16a2254c4e508c60694332447b8a42375a23ccc4308f211ea253c41b1d350fe61bc841707f215f425384a90d1219446144c7b89d231ea0cac19508e1329e6c381089887086c6534c4183de095a605c2890559193e617864f1815304e2e1861a9817346420049a389ce3a82350c4c90655166635084330b3122ae14a83ac862335cc18844af99021ab430a859b06f610bc2c184af08011a8627f84330b051a1e3368cb28d07083468d467981160bc41944671812e10f454743bb8d420eec76b4669849a3472320cebd1d5d16760f78c668a9b30f433b44dd834a1ca21ebceb70f010eee1dd8c130c9a0f5c10d83790ae2153c29c87591a221a0c308842d1a2a338441f43d78a9a0de42a782610a72105c10d857102663b4c7438dca8777153c2a682610a7215741c88c130ae6086c32686790cd220ac3ac87d503de13741f2881b06ee0f5c0818eb30fee025c21c83bb0c821a1c455867111f513762208c9319c21fdc422883f09ba1672334cc0b0b2a153413089a30e4a086c2a682610a7213a40f6825718ce184c308841b0cda17fc31a873d0f9219a41dd8eb10f9d268e2ca85730882324c67089a30fa21fcc41d81ef188519e63268c13043615cc2a786a10a7215741c88cfd10561d6417784271ab60f9440d837707ae040c6208ce51cae0e34216810f0cf20eea67ecc0b0b2a193460985730a9e1a8429c855d07220bbc2138d5b07ca268c40b872519fa040c1bb83d70c22310431a8e57085a0eea633cc6704ad31ee67e8c6798f615f2620c21b025e319c32f88fb1881364e1b88d6a9887139c2cec4530b39268e4d18758981720ac2ca882680bf017c109464d8c9a302c426464d8b1e38da138c78b04e21ce22a6c54d1886304a1fcc69d0d321a2432683f898871a8476b82630eb2098c4d1c5950ea92056131875a8cd3153c0dd8cb30ac208ca2a6cc13134619a42a68d928cd3302c2a6ce690ae61a8429c8c771d6a2054621879b107e206c2a683770d0e19a2621c55d07223ad41f285391daa153c2ca881706ee0f5c392857303da310a76ac6a11da90b7e0f782de8b3b06ec2ce4e698d42086c3cd86a104363b524d1cc131db23b6c3d789a31056364c63b883f1cd219a63348845091a32cc3ac49a38b2a163c423853918ee209c1bc84171076345430886510266372a40ac55d07220f9422989a307ae205276dced90436304e60987b69db31a8476bc79b1dab16543cb4dcb9b96097a23dc1bb08f51a0e132821b0ae60de40998ed3080212ce25b84b318821a0a769c265043604cc20a4ed184d219da767c4d9041a118c2f3c5e719753a761058282896b09b46c844ad84da12d46c884ad188112d6136843b096a1a9c2c14e8589be137438a4e7b987a19826ccc1330ae6344420a86111d0a100267fcd990992356a350c6a119fe364e71b884c99ff1a8413b85890b1631dc42284ef0a12) (ReplayFast.packedGroup 6 0x10f2001c45508b60a6416b85c50b5625d403589a90f4206a4021898d023a00ac1118df901de244c001800d09c6168c01885db110207cc0d345ab931a378c4a88df91c9a244a16bc06b0f4600ac03589a90352263408e8c6f007a258c4c68455035e254411186b683530b5c165883d135502161e283ea80d706a4489806b126605940b089af1c3e2292035c98d08ae116c03586371b62258a035c08512a206a448980d3131a047429c80ef0b8a16cc4ba8151110207cc03540858352244c069898d023a14e407785c70c16093c6e489b10ac20952035c06b0162021229cc98d08aa116c1118299836625420d4c84b035202bc0548881114a00c40208e5109c626bc0b588f2849f115422b81c903ba127c4d841a9931a04740d4818e801300ac0f980851aae1abc00485b50b4506a64c68865089e035c2e8895081af175430385d30bb6170408e802b03aa088c72580ef04aa093c001800d01ae03542a785390b4a069c0d485ab09ca198414c485383b6005a425c13f126521260a489ac8f4726a43d0c0b3016e22040a889328d73162402e46378c6e08ac13f899c8c6f1ae40db85310f06159c31b89b108aa115c3d188190f41210e2b4849c907b166c4d346b9907a157435c483d8ac226c20dec1cf045e06f241ac0a9016a227a083c033020d1c9e0198726905312bc2b348198916003a403c16711251fae3f5863382be0584448405d8c660174132826f0e7518ce319805c8feb115c22d81e103891fae4718173112d036e019845b08b201dc06d80268fa707b4633468f987a1a3a3dac45708b6078c0e246338eb61ee4319821b08ae3104309866d196621023ccc5670f07115c22a87068c67121c31947578eae24da3bec2cf059a27123bac45508b236fa3abc92908ee251a393c5270e091bd6158894680bb01743ce46f388ae115424e46e78bd607e2372c4631cf6364235cc1e90941197e4aa887706062542327c881060a26a2323c873125607cc493463983c2195231bc27f047d18160ea81d91295169e14a83aa862f0c5c156459b88ae11641e382c28a4b0e8c70943a188ae116c6d88d448563374c4934107829604ec267405d908e0174243852480bb041c02e884708aa1cbc42d84010ebd041e02e878880e308343af405d908e08a422a845b08b237b41d0805d020e166c4cd88dd023a17446dd895d0f0607541278d810c0a033c0698c8d0b82318c49280f50b4e01c403b87750ec6223445b82b11c5d174622a845b0365166e423805d0a49041e22a8457006a1ae43798dbd0de9017622a8457020e017424f4107874237242e88dad08ae115424e85690b3618dc1f38ded0a5e0f140838c631d8e1e042158c9b11ae36e44ca463788b211541d0859b055e115c423849d0ad217446d684871bda136c1f3810718c6097420987810a8215f434f8c9f1072118c39545a9816216a230ac2231b01166e22b8455093a15a438385d1090236b442384c5099a14bc22c8c110586042c700801b013a1854672844906ba0dc42cd4615898a1334297845508b20dcc1568357075a1134212859a874318541d085d108ae115424e8c111cc10e8630a863307fe00cc6f680f718c615ac1d083a30b06272464d825d899a12f412e4633908e14962b385248c2b1c142e8856707fd160e22d84590b0517462578d44844b0864112459b8fd63a42292c4570a49160e2d38c788a4f050407b8155099d149629284910912217a292c45508ae214c42c4501800e362227ec56b1b9a003a271c0e11bdd12c60f08282895f115422b81e3093d120622a845708fb018424f447b9baa25ba217cced06e1103e758800e880307ac76743ff8c9a212a1fec64d001d0f561c28d9c86770e1419d43bd8a0a3a621c6c817085e209a19dc043008e0f4219cccd30b45087610e8534832b125c0ca431188b20b02184c0d91a0908263218e6304110b9e10d830885c73a3c1fe42df89fa328a16ec161151d097e1bf84251cd1092e217837b095e193c12f86a70962160a0dcc2190a82319a0c5c5530876160a0c3c55708f903b62bb8ea50821003e42481871052003c21387d3084a201c20982dd01da1fd4273853f0f6a15f434682df0d3103b669481870c65003e694875701da04bc16e8187105218542e886330fea025c75d88190872062c0c388290c661fd43da87570c2a1744076812f1d76206421c81890a06025c188879903de0b740dc86130be219b4007820883731ed433b877c801f140c04b87b503de0b7430a86390dca33ec0e680b5049620f415b868503720cec19c82e705c60b6400743118f6a07bc16e8187105218542e8865f0c2632042f886ad0622212c31987f5012e140c10481bb107a3384216844109c6062a188c187105214046618ed7188d095e2a8858281db1df40c3882901da0bcc3fa82dd0f6a1c9c6c886130be21d5c341884281db1c9c0c38829081e0dfc403853f070a0dd420682dd01da1df412b879885bb12043da425790321ed410c8187105215cc6c8861119023a0c356883d04ae3acc293884a84af061c4148e390497141411bc2770b11083e63c8577081e0bd417b810f843e14d2076c8190f6a1df410c82dd0e4e07b40c3882904ca31f40818c7b0ab6184c30882370cda17e42ff81b7046a092c124810f19ca103c3e9841b100e03b41d48ce704ad03b63da821901da)))) (q (q (ReplayFast.packedGroup 6 0x1b6c24f88290b0607240f380091c420144697827d047d014602888ef11ca23ac45d886f03e6088c37f40518a62090c2628587023201444c783b7132d0146262858700ba08bc09d822f022e2364444898512b2088c06880510b5104ee1c681318b221e6a08cc4c50b0e25941db896c820f01b427e4009911e21ac451889f1136047472582230162348c00440fb8a7222da06cc4bd1b86149462884cd0652115422b8707093e079c6a388a9111e228c44f8e3b113501b62b486f280d722dc2b2806b115901a6001806900da000c709800301f60364297845508b2041c1b283a8820f115422c8dc3055a133425e8151065103ee197809981920dc2036c457065e316449b8333066a24ec4a1845508b20ab417c812510e638bc2d885c31c260e443ba852f00da23041d4815d0c36381c471406d8c8a049443980a70052384c1c8803708aa116c292893d059a01b447183b31caa04640e483db0362157449384a103ae251a036c0910086149a034c091000600dc297845508ae11640368069126e011c62c8da3055a02641a089430302238c2cd85271ad1026622a8459055a368c22b80ff18b2011c04884c5099a14bc1ac8dc10792238c04c8d9b1b5e093c482409985f20e4426684bd10e60ca471783a50b62304c46040698006115422c80fb024a0ab417c81311106029c0348e2f0b5a16e404c810704fa267a098c4551c2604943ba8091006e14bc22b8c5901fe0d040a5813b026238f41d4414b808e14bc2988529099e03dc1d4859b197d04c6297813b0752166c1ee85391396060448140fb8262000a036c00301f601b416d40d98296053c16b406d80da036411e89c281b3115422c8e13055a0e4417c83171c5e16c42d685c30b7234e40e380d9020e077c13f8989047b159c29c41df92e6233c4c58de31c96253a083c4c5020d036618b845508b20ab417c8e2f0b5a16e469c84c501b2041e13082750d7103660e380d912e209fc4c540d98a4a1df418b845508b20ab417c8e2f191a16c40538029007200dc22d80d9024e19540d88ca10b46048c08b88fc81b300e404880590392168c091811711fa036408341c7862e115422c82ad05f238bc2d685b91a7216c42e18c8d014e00a470983910072024422b845b03fe07f40e3847b0386077c0e4899b12ba048c72589c50a4a23720e3c2cf03b6168c0e3811d04fa262a0e3c125006e115c22d85b30b76010c26780d9118e233c11e81c68b77384c09280370b76149407b84cf008a25a408c88e68b6704442d9813b0b7722ec08b88ca8b670384084813b118e08f44674317824a223418b887b027e16ca2dac1130fbd16ce7098391024a00dc43885b302e621ba2d9c1db01560b3c01c80910086133c06780d910da0d6c08e887c862f049409f887102f209fc43f406d80da029c05585b3024a1e0c43d406d88aa116415682f9062e16c42de8e2f0b6604943c1887b0b76026403685b48b7707f42578878862f0c5c034806d0b6604942dac13f10e10c5e18b845508b20ab417c8039013216ec64680870b6604942e1845908aa0abc1c88457093e07240f3887d10ee00b4725812310da149444345b382a2221218bc4af062e259c0fe820112f609fc4d04317895e04943c18317005221e40fe887a862f0c5c25785c308b2115415783910072257c4b081d9024625a429288c71c9637244a443178b8607f418b4123859a048a18bc45908aa0abc1c88457093e127438381e712e2252c72588c90a4a15a216dc45508ae116449d8125055a21cc17c802900d2029c04385b10b5a16e404c82db095e24a40fe870712550b6e01c8947059e0b6c49e8525118224bc08e81dd0b490b6e01c82db125d03ee00180fb062e24fc210c45508b20abc1b2c42905590c5e001835f0263115422c8151055a0b5c2148e1281f70d7c1658003082603ec098815105af133422a84bd08b20ca41564131920a0514056887300d20c14647808681f7115422c80fb05f20ab207dc2cb015a0d9431d86590c7a170c16b841306be133422a84bd08b203ec2928e13055a0e4420e81310652054446080f1023a24ba07dc45508ae0c5c42180fa862f131413e85890ad2340c02e42d788420e44709424f81221314266845718b203fc1ac83c90fd5049622a8459062d003602180e1001903ee4a3893d0aca01ae2af800e8007000c46881590006234416b80d9024a01ac29783a701f501ae127806b078a0b5e479800311a2053416b45ab904a20fa29cc1bd001d10f62b3840989020dca127c00311a2093c0a68932849f000c4688e61049e23ca16bc24f12650a6609583ea849f000c468815f02ce244c06d88a4837b115422b8830834f045c11781bd04a61784304406b899a01ac4d789ad034e244c1f9852f0812115422d81b312a2208c3b881a50e3d069e00188d101b622944d7813b02de24ca06dc04101b5050e22b8459058501ae00188d100d6053c499406b935e01ac0b2891280d7000c0a188d08007000c127898c800701ac4c6811d000623cc068853901de1e8c0d341a987421fd20d3c0d1007626a44c6811d0056115c22c85bf0b8a172c6378ddf0596269c16183b1020a08a411787b512c5000e03589a9131a0474015804303520b5c2e287a10006229401c85a3191a17444a882231bf203bc48980cf001a2204717864f1091003622d84590062) (ReplayFast.packedGroup 6 0x3c20a7c0490006384c1c889531c96263a078c0c30012033e024811b031d030e0038009016e02d44bd40898b8612f4001806d1b86314426683290012012408d8e13072200dc2628dc106b201bc63180cf01e10126001806d1c26115422b804901fe0f7424e800300da384c22b804901fe0f74292800f037a2372024c00300da370c2928c5105f2002400388c9016a234c02488d5059602241b3863f0bb212f42668329031e045445d800d117a05846f5888e8113001c001806d0a4a144c46440498012001c001806d0a4a232405a8c5105f2115422d812510da012446e88cb023e063c2e98c8d011207cc6e388c48093000c036852511960b3c003800300da149446481db024a21b40148009007e02d40a74007800601b42928783000e237402488d3059a077446540498092000c0368525000e12f46e18c51099a0ca40048457018609fc0b3888e859b0024003800300da1494465811f009221b405780290f06237401f82cf192d001e001806d097a370c62884cd00920ca43c1800908ae001c05780a9111a21ac0618639110621e46f1887d08ee21dc1118778800f001c004811b0b5d09fe001806d0f06384c22b80ff0b360f7429c8902800f000c03680491c26115c16d82cd000e220c034c0ff07ba14e2003c2db059a09fc004811b000601b425e8dc318a2133402483290f060be47098391006e072c717808700ce0004003835b062e05ac03480430b36318c070891680d3115c03480c311210c5e036800308ae0ccc0618317122d0cce4538dc111650c5e22b80c31ca226da16dc00300da12f46e18c51099a0124194878305f2384c1c88009006e22340e58e2f124a22dc0208e5109c60b5e4e5816b12050b3601f8009023600ac0018c5100920be47098391059e09fc2d1835b0b82001c0438de310ee392c43e427f8f06378c31c8ca0839702bc03a80db9a46389a024c145018a116c22a8d43000604940368dc30a4a314417c8e130722002401b852f0a62036c05b80fb137623544aa891b008201bc31c807518c6259c4c885c70b9203ac11186190252107403283f303d226fc4e183c5009208a408640db828a000c0368525001209fc45e80db02c2223a06dc45b08aa350c001806d0a4a09fc462812511aa051406d8c5105f2002401b852f0a620104037863918c6231c46580eb007a072c08f859b11a60b2c6a8427f818a37a40a2845b08aa350c0018125001209fc16682d702c2237c22d84551a86000c0368525018a00dc0a28909024a246c26284cd08ae04a42cd806506ae07a40f0890b122e2494199876885af002408d800300da384c1c888a3112622a444d889103aa166c453803f05960462166c00901fa0b3213fc009008609fc166c633100d09fe004889102c2237a0efc2cb18dd071e72480f4829f047c64b406d8006108403641239c66168a08cc0d306b501b6001845508ae13f408c812500da127a08cc4fd0a5e11640018455055e37241d480f701f20ab400484cd097a0ca408c878303ae077c091897f129604840e387b5029e072c4af414f8f0625fc22c8455055e0e4422b87b50212257c6e788eb007a03fc0a78976838f000c22a8459055a1e0c00481d7055e03dc17c803708b637b401380670b5e021a091c1df001213f4001845508b20ab43c181d70a5e0abc1d480f705f200dc22d81c70086009c0338087191a174c091818e838f000c27e845508b20ab41578dc9097a133419482cd03be00243c181d702320be41c884571b9e071c07f827f11fa059c0af8481115a332c48f42cd88aa115c0e4849e84ff374412781f311ca053c4a9424f8b5e02220efc00909fa000c25e845508b20ab426683290f06075c29782af1b9204641d4839108ae221c43d88770242074c0ef8dcf10de03fc01d8883029f0b340a741df8f0621ec6e4887703a6046402181df0e4d08f60c785f70421077e004812100061e0c0eb84570186220c01f82cd192d075e05a80af10f5071e090811511f9053e1d983d88297003c2c4864c827b00fc01e8964827720142ca880880db016403641238242047c4c94119805a00a443b40fb816e378206dc02b005a231205dc80309162002036c0370a5e115425e84591c260ab41d4867901ee318a034c903059e23d2004c0690006002444b806d01f60494439802908aa116415682f91c260e443ba893f0a5e115c3c1892b016202ec08c893d0752036c4828de50b6216dc30c841d07e6250c1a38c59126e00fc6e4892703a6048c4974119824a1e0c05d8873125602c422a8459055a0be470983910a4a2304497811d011216c42e180f51b9236ca05dc45508b6371c323406d808200dc2668455097a115c22d8459127603ec15786f300da0ab41c883dd07c614946e180ff125e230419489370696047405d806f007e019401387070392033c49580b906b503ee4a3892f01b3159c2b0800e80a3143c6da40098006041c004856700a20324004852508aa116c6738371192606cc02e85391a0619346dd878681870d0c62c40518012370c2928c51006e133425e83290ace030c26284cd0a5e14c422d845919ce03ec020806f004e027c09e80eb0b360f141a940099b86314470984c5099a12f422b80090de6036419483dd018603fc6f483568013115422b849d1b8614943c181251c260e4401b853108aa115c2ae83dd01fe)) (q (ReplayFast.packedGroup 6 0x4429344ff8022321a087c011021d083e008820e843f004410f44fd80223b2a273c0111cb9049e008812689c700446c7438780220e1a267c011197d0e0e00883828973004463144a980221a2a24ac0111895009e008802680cb004403242bb892a0aec5fa830317d90aee18382ba892b28145018301140111ee18189ea88ef07340ec8bce88bf07340ec8a6e809b0b24026444f8a5e22ac00144218022320a173c26505cd0fe62b683f883bf00fc0ef40c3815e030a0fcc56d03f10bfe10c82fe82770eec09d41a7839e069a125c5530495107608f818e87f714fc74d406b83da01aa112c541044901461af8050851f1324147421d88b608721dac4ff07690016089800487e7110469e43db89e61d121b2c37d06c90cee220833a879715cc72f43c984d236621dbc4f10bdd03be2b689a281a31514254403384ea19c2005c02f1c19001606880ee80030c0c00285b1010e0004005803283bf02dc0ef43b38b221baa1d5c161146d0e962c9800e874312ec2608356871b0d2c377437982da05fc57a436f872e0344089862486cf27ec5d8830317590d96023804307ba0f3a1a8c9e7060a2c9a1a5c34b0dd50d360b6816914710d2e2c886e28013064c004433386a20d3426a431786aa0d443f741238052048a188c37d07950b3603084a284830914689824083ff00ac01489d883f707fc0fe8bd680ff29e453881fb1519016e1b087a680a7004403281e90acd00de008807f0acd00d66078a0b06063022019c02f06060b44666403182ce273a008c03100221b0a018c031059a014c01940318d620044361805b00a60dc435a8035042e098436f8031006e0cb420986e90d6a136c35f82ff8a821672078c67705ae184c2888686806b0b3413b86ba8067016c018803701e21622008c01100a61b1a008c6b100b6014c17c836f0022027c35a8033006a0bfc04b8a69143e088c54042ff86c21b7a17ec20d1c9d014e02986ed19ee098435a86e90a8214243588c930b0e3acc367842d0da60dec13b86bb0d7e085c2ad8d9885f7165400742df84462dd216dcd91034a1a3a16bc1ef05bd0b3e2a28d0e859b014c37642bb860a2faa0fcc4e708a206940fc8465059a342c34f85e90576198a166c2fb060e1b9c25c41f989ce1984333865b0b3e17ac34e81f905fe342a15dc2fd03f10ae629f843319550a861358676853f105c29f84e718ba17ca13fc3790b31075e2758472837f342c64e846480a7014c37441bd807616d207dc0fb065506a60bd817315f1055e53081771449053e29983ac82872ce46928aee824b052461a40ff9b520fea07dc2eb06e103c61b88d84819f1c1c2b3408989d21f4a036c2c107a101ae2f3846280a7164436f404d850e014c706862f0722355415c404b817e3b02004cd491a9e37e2003c0af015200246ee886b000e21bc025815f10e1012e728816b1111001e0578009000e37743c1888d015221ac31c887900d2220c23b804d0082138c025404d8006115422b80350de2117c43b404b815e00244388009015e02a44358ddd1c3e01260b28888801b057c48d4009801a002407d400d88b6001c22b8db10152002402488ad001a229c00180070f0622dc22d84551a86226c22f8457113a11dc0258565109d012e3c1855f116d01260548009001a229c00180070f0622dc22d84551a86226c22f8457009222440d4889d08ee0e84451822f0f3d012602480030152002400688a7050e001c3c188b708b611546a1889b08be00c405280430252019445181e1113a11dc02586231c8e0a7a025c193009a012c2f185df0cba06fc6f9824d0929012600180a9001200344538287000e1e0c45b845b08aa350c44d845f0062013405284c5099a0cbc1ae8049008601ac70281290722019415081e10c3a227430682ba80d702a400480070f0601aa024c32f0152229c05480070f0622dc05488910006001c02581a9113a0aec23b862d0bc63534451400d81520024024834100da02a4003800900061e0c45b845b08aa350c44d845f028601241a0800d052a14bc2cd808902ae0eaa044c8ad000602241ca8157111d022622a8800801b22cc00182950a5e11544578c3700da00342cd8893115a0e9c1f983930ffd01b6459816b112101a61a1804988ae0c42004c06f014a0272003c0b503ae20d405b897b000e05ac6a383471309001e475800d1b8a24340b2898480070024024811b0056001c0018c5105f2384c1c88089024a075c078806900da174c2ea80c310f6214c441406d8012000c0448125000e075c067406981e2000c0368e1308ae01a2078c00900060224092800703ae012408d80f11c320024001800703ae012408d8c5105f2384c1c885c1018603d443e82231b9221da078c00900060224092800703ae012408d8c5105f2384c1c8888d1c32030e64685c10a02021a044c007000601b46e18c51099a12f419480c301fe02244e18989029e07644cd4089800e02240de81dd03b625c2044c00308ae0b6416780f113661754023808918b106f606180030092384c1c88e030011053e0a7803f05960024024811b0006384c1c881190b6a24940068902829f01b400489b91b82166c16b40ff8186000c0368e1308aa115c24e849f07ba07240f380ff037a0024024811b0006384c1c8818f1c06174c16585c1029d06f60618049089e219c4c8895501ae) (q (ReplayFast.packedGroup 6 0x7439d4017802e2cc2436c02b005e00a44ee4811835a356440846e78dce21b2444c16902ce2a2a443cb9b03aa2dea35ac03f0d69220e0528e1b014d22061e18d7318990b4616582d11649044e0898a9f022e2ad20decb8b16ea2bac5c68ab303aa06f243fc2291b4a08b243ec87d17522ebc5d58bb113f22e6c57a8287060e076408b8ccc8e17171c385487d807e00ec595487b888e37d471148798cf22a6243bc4a519aa018c616486f852a000c7078cda8dcf02d4373486d8dce02e405889f8805b00ac016802913b521ae00f8e7e8caf195c6248867833a08e4110486590ca057c0b28b3490cb2b9c0b58b728deb2cfc5d9817715e9191e37a86470e41005e2e985c10baa00ac30d80171655217e5318afb02fe2e9a118c679152908b61168bfd163a08bc5ea422d845a2c541158b04845b08b41188bce90b308b41188bd08c7f08b41188b82828718fc0a1473b804204e238ec73b0e3a059c0b78b2e8e771cec52e4853805600bc566484f822a047c58a41cd83b207345c140eb81d612e2425c4591951212602f83ea908701d430d8ae086b7044c1ad48319062057c0b28b2e837b0b440de47ef80761fba41eca4702ce2b72004cb8717362cfc0048b7a906b05bc511435b86b606f40698ad285b328d41bc8b1c816f02dc16c8c9690632dac0b58ae0900f00bc05b8806807b00ec01e47099656057c5b2463d816a1c220a1c1430c7a28f40bf8ad2905308ac57440ab81561c22412cad702ca2c42411c15f02d205ac5b0423d816a08f238cc11b0e3120560e981d916ed02ae05c80aa8ba317440d9881188b614d2403c2d1192d1ffe0ea82230d7d1fd62ed8138807b00fc01e8b028fdf00f401c8a288063057c01847eb94fe05a451647df81820dca3e9cab3155a057c55047a397222d4c0af8b0c8f4327d40af89e48f3f2c2c1818b0c8f0f188c0af86de8ee30bec3ac45f58ee217d23c1cc9307fd1df60b98b12862f162c2c484bb062d044e08e811b02262bb22d4c5a913e91dd60b08b528ee31dc40b0815f14291dc654f8173143118fe31e863f02da05a451147698a1e2c4a3a2ca770a1e29f23a1ca070a1e280a373c6e7015e02dc50146e793ea02cc5c840a78dce294c05389f4815b02a405687428e671ccc52e40ad816602b44e8474393f2029c52e40a9815e02dc05489d48e772bd40c08bb28e670de45d0472782ce05ac53d471d946a05ac5494719823e045455147099a6e342453b46f19722143c5cb4687958e143c56146718d0e19c450a46ed94a62bac0c08b948dd3063c05b80a914ed1b9e05780a913a51b7e575816114550f2e2ad83ca85130a24605849705811b4e106872881f703ec1b946cf897e134419446c795722a9c0b38a1e8d87076435fc11d1af917d650b8aab02ce2a72108c5f5042117262e4873c815702ac52e4663837a2bd4570811b023103d623b866317362bd45c3822f01e91aee52586b982ce2b8235bcc2102d62cc22cfc9e915fa167c57046b5807228ca358c0ab01622742148ccd7057e0a441d646af82de059c59a468f82de059c554468b82ce27b2343c16702da2a9233cc16702da2c8a338c1691439199e06383728cc702d40e3c11b038d19762898a108cb7003c2ca879a87ff0e941ff46558a262b3a07ac11d1afe03d2327c2d119311936730823b0611191625e84cd064d07760f98b7e83b707540ec8bbc83a307740e881db039a2f4a0e8c1dd178e07445f141dd839e07740ec8bcc8c871354203807c8c2f07546ae406b9d3a01aa170c2e10c2d18fe56d8b3902ce291231ec63d02f2058c0ba8a248c7b050c0b0815f145d06a60ab81a902be059451c41578c7a06a40ab463d947a2b4c0c08b428c7708e466746399c46372a000c2d1000112de0dd8439056e12da31bc5670936019225bc0970a06190c1048601096e33f227fc04109fd065e0cb81ac8c67131c26883568c5f133426283568c5b006c04e46258056376a0e5c2f9039506a60b081a880bf018c02f462394822cdc0b38ad68c3b2f0460082231591176e00e85da838b06740e246198e1a040c38e461581fa2d040af8167149918365d5830713f1182e66085b90585182652e8b8703fa2e4208ccb0d16562c9c55380b5023117de5198a151462046601f82c9023117ae2f5870e8be707cc00445b3843216ca10bc219042d17be10682d68bd71c3413186f88b97172c40e84311059179e2358d948bc7277c504822313fd0ab614a82ad000632a22f0c0bd017e0a0a2efc19f03e2176e00d8220842f085c3c545d9808a078c03245bf8b7239d415585be8ba306640d944f589ee13d427887428b9710dc40845c98eaa0d843a045c786c21c6202dc05b0f4917162e285130a222db22e2cb530a1e2d62138c51117ed099e13387b9102a1e72133c27104d6099c39b42738e7609cc399448989121b922dfc19908e516f638887170d0a1c4a2ddcb9916f2088c55b45b98046009411045b795ca059c52745b580c60f9a2d9c2170e1116be0f7826b04b50e9e29a83a7052a000a2d4c9e502ce274a0e0c1c103c6159a2d1c3dd001d167e0f98de6851b0a34157459d81a6185219bc453056e0cda2ccc4550a69160e09583a307cd13e61358d2684af13e412b4527841a01aa039c073011d149601081ac864300a4016802f00562afc4ed83211579140606e8e708023) (ReplayFast.packedGroup 6 0x36009800d0531080676a823e83fb015c1f5401380260034424403185f61f541b087f6802700340188d77034e02f41f283991ae615d421280130a6a38dc2ed809c83f715d463b8c49090a180c43340138062054c00681a71aee35cc009808e80630034424800d00620f920e2c1fb176100c60068031034f33bc1f54031806209f40ae82771bd633cc04740318b1234342648e2280371a1c2888654801b006c0ac800d006216d461f82128063006c0ac800d02b200c471184c904f61622018c27b1a19003600d842d001a204c1b58eb302560f9c1ce858306e6032402a86671cc215d40088535042a38dc01883aa82472e4c57b8a5f17122e740fe81a6806307040918201060e00c44f081611399048e100830713c627bc0b989d080eb048c08a811f160d0036006801b00e704ac1f3400d80363984039800d0886388c17b814d0f46028c03a400d803615d40a681550dce03dc2238073073a0e8c1c88e610f4601d41a78029109e00340c785350ba6323471b8e170b3e057c449861880e7006c730814d00e6006c1d181c51d660554108839d0eca0b4422a80511c16121c38a84010e790b467598211085a15d429a82151c6e0802108c513057508063b287a50faa1f2c3e4873d0f1e15041bd855b0791071600d8e61088e18e417b814d01460712014c6e7172227e4014887c83f7144c5c941cf9302144c4dd41c194b220f40b0815f1461023e11e81c500eb130426986ba80e707ec28988c91761006e00d8eb31a1a09ec03a801b1d6610ac03a85b5187e0dcc05e801b1d66343428485751c6e09f40ae807309da34fc1d08cd90c15006e03a8c3f0b6a084c03a801b02a60dac61f81c10142023a0e6c7750b89023e0478cf304ee0a0a0e0c0750036054c1b585b5017a30fc3ca80a10389048e01e8123169a2d445a381d5100d048e01e86e702be1e841688b01160e1e7c0e78122817b115c22a849f00a1004e6fb81290025023e44e80bd0d75006e03a8c3f0b6a084c03a8e2b06d630fc05081cd02ba023c00f801d00360afc1558e6f0076214c141811304ee070444e863d0f4602f438484771aa620f20e6c0a102ba023c00d8e6f038b144c11e41bd94ee144454a40bd89a60842052c1cf0c9d020e09483e680eb020c7598d0d04f6020c7598d0d072215742ba8e3704fa33cc2b380a5068e0d3c69f815d07320e7c03a80bd037a0464257889703810466089851308ee04645578b5b0ffe2d2208cc15f023106f61db81e70a4902f61a385670aea02f429a8513001902f61a386e7069e14242ba85310bbe176c6678333013a11f42348513040101d669f83470dce044c2b387d30f4602f40c785d30b8201d430d8ad6817b24ac0de853503ce3372052c0831d6638dc6798d0d04fa044c2b38509072215742ba80bd087a0e641cf8535047a17d42e38373068201840528ccf19ba07140e6835b08be059c52187ff147d117e56c87ff15a90d6e0b0815f08be17da0e6c03b0bea29640e6835b0592188e52d8af302e62cf22e3c4c109a6144c35d44d382c2057c2898a348983144c44e4211842205840af8a2a887b09f40ae8667047a044c28985f5113a18f4331423d8c461e1c108c6df02e6294a107cb0f16aa05cc53c41fb961e39cc5aa4009801227e205ec43d0c5d020e2ba84470106221c2128639089e057426084c9018a01ca041c0831a8e111c212815d017a21ea07ac4f50b92016c62086130be2144c69a4083888e3a141bf836b072215742ba8887084a18e4227829102ba0eb426084d3099219ec3ca808300e621bc2c4806100aa029466c826119ba22ac1078487038a16f40fd80f5041a22743a0870881eb11dc08982110bea03d4391870d0e1e03c411e45bd8b92016c3b381ef0cee184c2f4866d0b7a08340fb45bd8b8e16f23a0c7530e960adc3a0489d95ea29740b98b3e910f111c21286390992210e13e85888eeb057c598400d91ee003449d46639c92210a108c4771736182442e82108c2b14d411c821f0ace01646c143ab914618541d58b408c1f05d4545420197522ae4443866283f7183c3ba8a7680ff07ec03f820117cd01466da80510a2225ea378cbb50de1191644e8399073e191429a48cf95ee05fc52f48c996d2057c59648c785d631a2004c009114f07cc5bd46af8d5e229c51d48c596ce05ac56f431f9c260c7a45ec32d003e0bc471a48bb85e20202459c19d189122be25e84cd064522b625e84cd06552276227889c840308045e448ab88da11bc66e8d6081d714c429780ea91532bec5dc817716891ad602b83e6807700ec35a48a782d62a6a452c03f00762bca1f4c4a300c60fa2451c61515c5227e716886a904b20940b5815f16ad1fc607d832c8f2b04a43ca41fb83f601fa317cdc10c5d1f665fb8a7703022c323e6c7f106c21f323cac5751c390e0e1c187948e33124424687d882271c64089489d9ac20cb244dc1ed1bad225e0ce85348f3721dc6bd4795854e009a385c0131c2a04e21dbc5d11c2e16621cdc1ef076d07e638587950f3607e43c742ad87360ab22a6c54508c215343304893969207cc4f8485d91262ae216fcab305be2e2a19acbb314ba0cd45d7485795862f741118bba8b7716ec59d818518c22942428c85710ba2142449cb9b04462dea448c42906560c8c04683708013002455c488f9bc6079466e85348e77))))) (q (q (q (ReplayFast.packedGroup 6 0x46c701818f0ba61704061861b06c6005a018c0f51ae60f940d3800d0aea00c413b8ccb03fa110c31780e71aea03d46b9800d0062332c0d381fd0c5e0f942ba82770886039c6b0827b05f61dc439487d5041a0aea0fec34101ea069c6b9800d0062332c2c283e503fa381c2238405080604d409b827b046221dc6bc8383052222cc2424231853206f417d8eb90ee100c601884431a1900c61a080f518ee35e46b981a7001a381c63a82fb038e00c4118800f091a20fa1a0c0f519cd0b8663b869105050b7e6078379152108062cc82ae83bf05a453341c790be143c39941bb8006325c40382c91365067e0f3870b090201f423481af1b0503d6006819f01ea35bc22185090cce0c746db831b0aea071c2b384730376115c22785b5093d071e6b785090aea159c6e481bb8cce0c7403e419f801a03d40cf8c3f06e2110c2848e3707ce06ec1b985b50aea159c03e80e9189e1fd41008c48837736b42b3419f81ea00342ba8567038e161413b819f080a110c20183ad06d6359c260844f055214d4667849e833f003407a8567038e161413b82611c86121c728835f1c0e04bc2168575088e039c1a081df089e03a429a807d02720dd426b801d00ce33440cf8d9509da0be413e81130a4a085c1dc85a9010e32342e9818f03760b7c39842178772085c2d98558842f1c8437e86fb0dee0e6c380419f84ee135c130848709d6085c0cf42ad89ee07ac28a867f0cfa30bc2f6825b04061e343d84217842e08340dd42178eb21d3439c82170b2d06ee27b81eb0a2a19fc33e8c2f0bda096c10187b103761e2a110c73d0f4a1f3c2f7878e842f1d643a684190e79077e1cc8429081214d20e3cc771a1a1624221840306d60dc426982a908f9067e38787150df21c7c0f782e081eb00340a2800d0292159c2ba819f07ce36b400680e91c56077c100853504ee16142da87f5080e03d47548325199e313a07ac00d0ace067c71583e71b5a077c2c282770aea03a4100853500be1fd4221821504c230fc66580ad1c0e044c24383b710ce16e415582bf090a03d436381c7042e1d6439e87390e8e1d2c2538736842f182410686e912fa2f745dd897901ad03d62e4821107d203d2100c405071d077e02f8282838f17ac2ac419f8ace121c2ae800d1c0e15d41c882010b0a0fe413b819f05f20d3c32280e70886100c1488cc918d2333c24f87070392079c056826103be1b1c11081c7042e215a110cb9101161b0c5cd41df805a02b408985130b5208840c785d30bae030c0ef8ac08443022c5c586bf1565039e07387f4833f080413b85850ace00342ba83d3080a100c22783ad01d214d4156822108ce067c32143d387a6052422784ed00f90f4e22a849701d2346c1e943f984fa08021e9c44710d601f416183a084030e442b38487001a381c2ba8c771a1a162410084050886100c27784c50a6a0eb466480e9042a0e741e980ad0506082c383846b1d0a0fe443f85150cfe1ccc3638c2f038e1e2c768873687f3172402d876704d218742de80f5060a0fa604b87c287a704fc006439d98ee356c120429985321bc205bcc97016e0b2c10b8bf2871709bc25b42998a261d142878167162508066868589080635aa05ec3e90946079c718408b85be144c42e4037828609ec047400d801a15d401b86b5187e02f4702837107ce3acc284812b0402022c07582991ad9080601b8c3f017a0dc47598d0d04c20f9c0958347001a0bac2848e2b189a38142da86b50aea133c0ae83130632135471b827b032e3454242823d08e60ee205ec037187e16d405e82131bd60e2c100808e871716d435a8628869f0bbc67840bd806e30fc2da8213001a00dc1c584470a1238dc2da8201187e15d41ce80bd011e07341a7809d00f600746688c4e873b00dc715438b884e30ec1968ea9071633aa14cc1f1004a00840cf8d3a833714fc1fc40d58a262cda01bc00d0aea31c4223850905d610a401b808b011a03546bb8e3719e60e7414c8ce711020d1c18e844f09aa34340f8819704c2084c0cd8c33090a08f41dcc511042d0e7606a800d18e2111c21488c710ee38dc6798d77006e02341098ce7039903560068037011a31c422382eb0a1210b42ba83d307c6343471b8deb19e60e7406a8356842f171c10b86ff041a1cc206acdb704c20234045842905f205440aa827b089e0eb42b381131ada0dd424385d903e2121400c84e30bea08f41d581c10a16171c06a82171bf61dbc1dc8778873b1254671860a806f00342148c71088e142401b82991086057201bc00d085231c422382eb0a1215d41f18d0d04c2167c1d1839d01ee3984196832b115a14d41a08347098613ac10a82931176185411088670032121401b8567090e053411e85c78ab208343a987390e6212243a842db8f6e0b6c41b45598c321c3437c85590e45167e214858384fa0572267c5310a5e133a292c88309eb02d435844d389761a82055c63d0155130614882bf0732212a22fc89d08be058435c445f9496057c51a443d887a183c51a443d82f205cc58e43c984ee09021adc50f0a261df453e42019bee33cc01080e304ee08020fcc65109ea0dac02d85c90ece08443e681ef05b607e43888713096e1c5a199c6c50dd6106436a42f78a2601d2168c0c500a5073637885c502be07342898768839b1bc43d185110399004e3a185110cb9) (ReplayFast.packedGroup 6 0x159c24385d9093216ac278838f025e05044358113055e0ab4074813904f2088410b80670452090c0a785a90a2a085421680870cfe19f42d88c2f0d46181c750856f04a61eec0688762871f088411e4379938e25040b2892086c70d8c542817102d62c7a0eec35f06d630e46b78371013207742bb83851d8a0c6c1778c3b025e050409b837887073ab45834379878a0f0c02a80a705f20a0c089856704c2121c1bc85a904f2043c1ed8ec90186145418a867f0cfa30bc2f68ea10f4e1a0c04b824f14a50de6243826100aa143413c810f1d920a4c14a8315041a1c0c390854d0e1d04c6098879c83bb02646b78c3907c20f740ee857506f2162c13b8ca70a020e0c062c0c5150a05ac0b78a36870705741108c57029d0de61ee85750a0215d4141827702ba095662a80e90fe9077661c809907ba112c0ee8379044209521bcc44b0fda271a12ac92d114205bc4c341dd87ba140404c8c391ade359c141844b02ba1cec0d68d8b01d204e40ee87ed0189077603380990506362c2258d6f1872029c1b582f907ba1574128814f0fda29540ec811304aa10740ee8e7c84ab174c2ea8c8d0c0e021c2f1825486cf2b146588be086c73abc5db435590f2217a036c44b00d90d3e27180191cc90d061f08043194e0f040874333874a103a18dcc3707aa0daa18ac7590b221d6a181c5910efe1edc41b883f09121ca2118c23113790b0626384d106b90ab625f84d106550a8e70988ac8533126c2b3417396122d3c0b98a7485231b3437584170da909c61ee83fe84b31f542c887d68463144c4c1422b892e1994160422184a2083410bc7470e9a105c3ac4213962e059c54140db8166036a100cbf90a22308a0fecc190a222f9a0fcc24503ab17642b341d18e5608343ad41c787661bba0e1cbfb04e230820d3c449089a0bcc71140f581ea307c50983031839051e40a8b7503aa2e2a05ec7190179005e00b836681eb03d45068301141d03d61828307183503966d08cdd047d005e00b860c81ab08ac2ce40d39566034c59b40cf97e22f845ab8bf9158a2fbc08e8dfc818b2a5c5db8167166500ae0158cb08187136426f872080472f9c42c8b0e801b00342d08022817b1f8c3ee4073953230640bc8b70805339ac24e40238046003413d858a8047008c0aa802302b2008c0a0802300e600342c380e50046398467082c507220e8c269836b018620c4014405b8af2016c2304023804604a400685750b0e042c2628d86804700342d08023017a069c00681c306aa03140a380e51c82035205ec00d0b420394067800d19c2071c05e81c306aa03d41f241c7819e008c0e180e5001a16840068ce106aa322c6bc814501a9033e0e1800d0b42369c0068587038e132467080230386031406785b50425033e63480ce838f00342c384c90b42008c6a381c301ca05141d5840d19220f8c19982d08387008c00685a11ade00342d080231a8e03940a2808e834f0c6c1b540e5801a09f42c54023801a071c01183e5001a008c67081a7017a31140e181d11ae6332c17d885101c907460e181a70046003467080bd01eb311407a41a7801a069c0e3c65319e5069e00685a1034d03d617d885101e9069e0d380231091069e011800d19c235e40e18023038e069c0a481cc838f070c006802302ba33240d386f105321adc28887d88387008c67341bd829e144407ac6af1d01039643288a880b7198461e8258804700342c5827b001a016c2d081c3001a168402d80e5001a16842c3805b01ea38ac0de80231ad6052404741c3987e02820dec4c909760394193414f83861bb2053c4f5014d039661f8370804715d4094810b00460394071820081eb00342c5827b029e05240a7800d0b42162c66480f519c2016c7008277113e0aac0de41c38e4e39e458841bd86d606f4108871c837b088438a41b598da094a0a7c00d0b1609ec07a800d0b420dac02d8c3f07ce04a4050808e81eb016c71540d582ae117c287886480ef01dc06a40a58a262aca03bc51317022e2c4fa80a51719016e0068ce10b42161c02d84c9097610a44488d93055211f42b3405b801a162c13b80f50b0e01dc70085a1199213142ba80e906d60f8c264826119c2052413d8c5b019a159c09c80e71c2a358424d805b0e3903d609f807680b7016c3b3821903f101de2ba800d0b0e131403b83990a6a132420885a106d6162c3ca80f51c6e09ec088c5db0146023a07ac15300ed030e28980b7904a2c6203bc00d0b06162a018cb971626059c53e4017860a0c044fb400d802e05040064017801a0514006801700ee03d46b9809c802f00c407a800d016e005c05e8505018622041f28877090a368461940c3817a141422b857510ee006e2758ea900f9005e07a8031016e0034703812f0aea006c00b835f11020f946b98d771d56113c1b8850908861624130873b0386030c3f8814f09ae090c3b882fb07722144156821681870c5403e40b788520f9200bc031065a0a54001800d0c5603d467380ad0036381c2ba83e51ae635dc1f582a3022206d4016801704c2084c32280e90de2219c32b82770fde38240e880b7037a059c17d88511661005e00d80f51aee06d41f58111001a339c0568e0718ee0bec0e38851196e19c433c8017031e22e406b8a6c803700c407a8c4507c9005e54381671635004e05686f10026033438581c90036)) (q (ReplayFast.packedGroup 6 0xc14a802300a222bc36d849d07ba073c018c6d71921008e00980390f06000c14a8d6f115a0daa009c023002600c413e806f07fe324c3cd858918ee162c3b88d2d097619d41e28673073a04fc32d822d04de144c0b9406f829a04b41f6837d1c7e363401a40318026008c018806f06fa0ffc3138ebb05c209dc073406f8062004c01183ed00c6128c14183ff1d76338413b873b07863962018c013004600c403783ff19260b8467082cd0142042401b406f87fe324c67082cd06e100c60118013078a00c41ff80370aea324c17082770146176c62a403187860f14018837d006a387c1ff8627028615d4649858506e20dac1668d8d090a0374433403199da0fb409483ff192610bc050803680371b3c6b5801a8027008c0098151028a0ffc0e18c931add004e0118013078a0ffc2ba858b04fa193413b8c5702b9004e011801304fa00c409f81910b8a0ffc64980a106b610f2018c01300461e0c04c4013804600c400983ff038606f46498cc8802700c403783df0722008c1e183ff0386324c75d81411992004a018c02300620ffc0de8c93187100c603780230786387c17d83ff19263aac1b58771188a2144369803080df008c02dc13b001d00d624e84a51ace078c632402387ba0f8401c805b0ace0a0c0118043078a0f1c2c58151029a04fc0c880df0bb201940e4849b03ce00d464882b304b2035c15d40358bb2162c19688bd192a0a5404f803500fe024a01ac2210fda0342011c05b0ace0a0c01c83e107ba054409f81910bb207e40378095192208c401181310b12324c2c584bb014231542df807f056600d439a4023845a144c01140959d6a30dc71c838d04b204c431b828b042208b2037cd6b065a1b3c2c4838d00ca126c146884b055d00d601a8211165a05fc548405b80720f742ae827d0ace01bc2bb8385186e3aec1fa8d8b0a020e3404a8145026a219c02d8279026e30dc1c2857707c20f7410e810f1992139c17a80cd07860a4c31b82b280b71b9c0978113042a15dc1f7848704c20be41778d6b065a3aa4192801b052a179c26b8485055e360c23e85b9039231d4114805b036a071202dc6e7022602ac04587610efe016c3bb40c593f2229c5c840ab831e174c2ea86590c0e107c129859103a20e0a04acc3b1d1200da037c56704fa00e41f083dd0aba07f404a814500de32441188d8b01d2044c68d8139019a031400a806503ce048a04ac3dd007209f42b381fd0f5e05740fb83c51b160f1c08484bf098e134411883531922351c3f683230156248c43489450bce02520fbc27d007207dc01b41fd82aa14040378c91046107de6f5815c83d702dc289883083bb23e40af891c83871bc42e281cd02ca0f140e141db828a21ac74641098aea04a4059cd8704760422000c0b3000103c613180f0835304bc0d441bf8ae23a9a0d9c11d0c2d064e17d8d00824f0e0415340d585da3b22067c26f041101be36788bd0a022e7c0ae403987ba00e40378c371926033c71f81510545033e02e852f0a5211542e880cf12ae164441b84dd0efd033e22a80c304a20a0c130859100e70b6c3bf406f86d635bc151403987c20f740ee8c37192601cc02183c5078e00e406084ff06e61c1468e806f02a209f406780d50bb2079c06b8b5517ce05f45fc40d781ae049c0be8ab113e62d745a581f304461c0a093ca0b0c3a2f040f9870281af2dbc5688c0714262f6c2f98bc481ab07f4100817d16e214445aa40cf81820f8427f8299018630dc68e83dd0e0a07241e28c93105e0d7c1288567090e17640f384990b56114c27882210a2a19fc06880cf07e210dc61581ed0f7103465ab8ac517c22f2c5f480d5177d033e4168591105501be17c8349186e324c417832f076203440ae8db700de159c15e81e706f216ac229812701ae02540b280b5019d035e45f891901ae2452093c935118624e406bc3970c3d02560b2895b1332236c06b841c807301cc1e383c503ba30dc649882f065e0d7c1f083dd0aba0b04382819302a238fc064813f04fa049c17c82eb03920a641ae80c309de32942838295055e329c0128285045206cc0168039012601fc2ec81fd040205f40c28a4c81271be43a88731037e1d6201cc2510b56088410b845303d6076c04980950072013c24785150cfe179461581f7010e16c42d6860705d2094c5ef41db94e6286c520859d14c900e601c809306ce06140bd8b4e8327077403983c7078a0b046c5828280e707746498c3707c20f74039809101820d2427f834706860dcc1e8852b0a660e242b385011a36121c2ec84990486034413e81930262076c137826504e5076e58f8b5f02ee305a0c9c5ab0442085c098826f040d0346060815d063a01ea039c1dd19260f84068814d019204fc13e8193041e071c288806500e617640f381f900fe099c30e87308327324c61b835f07c20f7412884df052201942b381f9090e12642d58221042e13c428a81311d2e1a02068c1dd01a20eac0a283ab028230dc1f0855d0506044c2b38193018a0f0c1a2819f0245064e458890102ce2502091c0a70756095462a82290472048c0da81db0425048e5c4812303262df20dac1b5042503461ee81dd186e324c1af8c9106d203446db8155028a07042fa8397071f202c2c8880881a330dc1ee83e11926029c148828304c2019414c81c904a2137c64882f90aba) (q (ReplayFast.packedGroup 6 0x50c39d8db1000a09ec14083c50286091412a4033809a0f141df842d000a09ec14082590066112c1b081430e6610f42bb8145028202a44478038809b001413d82810b1609640198361062a025c5498a8b02e22972011c00504f6008c01dc03b00271784020801307fd00ee2ba83168047001413d803b0b1200a4011803d899212ec0a281490651008e002802304f60f1414081428077008c1e283bf085a001413d82810052112c2138ce5025e05140a080ad1d5213ac606803982260ffc019855d062a025c01c8a571a6609d43dc40398ce21fac0c785d50c0e06cc0ef8a2680671fe42c887f68047001413d858b0052008c0198035870a3b32019c00505020ffc0e383dd006e05140a4873b10d6076c45e838719b201b2011c00504f600a41d883c1078e3b342c5827104f6162c094804305020fb416882f9004603840a488bd0271008e18a80230ff2025c019833514c2296c19889d080671fb404b8af102c6293a014c0051b4e324c06583ff038e004e1f08052801305ec52b4005802605240148005001201440098d710a520564019809508520dcc3ef8055099d00ce00485668053001426283c500120144266859b01e604a400984290ace0fb2011c591004500260098149002600146e184bd08ae00a41ee80330856054c320828300ba098400440338026056400980051b861b6c25e8153050609840198035099a3adc36d85291ae2387c2674035899a14bc29484bd07a205640ad8eb700d2133a019c013000a370c25e8457005213141e2858700ba002622a80c30b2201cc39440058026054c00981490026056c1418005001200d4019837d07fe324c13b81110c4d00d6002807f0026002401a878306d500d601a839f084613ac61983ff0052367c64980d519c100ce055800507fd00b600783bb0f8d002603f8005005a3a2c233800907da018c251812919da0ffc2ba850500f6023a016c00900fe00141f681291d1633b4009802d085619041ff402d89d60c9c045803680130254002c0130292002400983c5078200141f083dd0856010c2bb83f50072329a004c00507ba004c03780df0786023c019801302b6056400283dd0aba10ac1fa8c350882096414180cd013600f4026803b001201d43d140098a26002423b803d005a1b9c08980e702320a5c64b404d81460aaa019c013000a0f740308033011d00ee016811300ee0412019c42b186a0282002c013000a0f840a4803309fe00ec1e2828301ae362a01dc00507c200cc27f803b00fe127c00984270292034c0a180b3077e0f0c2258c490a0a360c0ce82391cb100ce0098005062601fc6b8815910da0524185831905f20f840e481e71ace0cbc05283c5078e00cc040892d118624e443a8935126202c408e804c810321b4040811b023e2332040c08102ca243c48a8919016a0132040c88b130e256c05781f3049d00ce1e383c50066029c2658080814f0cfc03c8032814b00146b3832f0392004c1898d7102b221b40a4831905f20f8408980a5014e070402680b30786188c0628a4902ce2b7a062c16102be28ca059c1a902ae16dc0b58834814b359c0308e1f06920d0c1e8852b00f5028e00f80a2813708e413c408b85d632f2002c013084e00141e283c70156026c1f080a4800b00ec03f8005093e004c213814902b6056406f83bf078602cc2258c6501a20a0c0d7808b01b61c0c62a80c50a2624b2059c0b3093d0346009814901be0f0c03f828301a2036e63285070c7502ce28281fa800b004c21383e1000a0f141e380ab013602960598282800b004c0a4808f00fe078c0f380130292056c0ac82f901d2022c0828513014a2bac4fa8b3701b60012082c0090f4503a6009807f00c2104c0ac81e70642078c0e4803b05f20f841ee80130292037c1e181590226056c3738cb9055e028419782f70e120134073cb6302be2c9a06fc1eb01cd00ee03f849b07c2004c0a4842700760f141e380ab0506362c04d84ff01af035c4a2890702f6226206bc0d7124605bc44a40d782c2059445a409b89a2131c1a987ed1382144c4c3403b8026109c0a4815b02b213ac03f849b07c2026c18984ff08e621b4053823d0382034c06a803b02ad03561df844b19ba189a01dc11308ba0be40d48a5503b208ac01d88c505920a1c19c40d399260da40e380648137004c0a4808f0026056c373815900fe044c213814905f20f741d8809b01be07fc07383bf0786112c31380d5114a035c3d187d301a62bac59b89f517162e3c71382cb0b62170c2e685a5000a092408240d78dce117417c851313f22cfc5cd8e2701ae07642d8808b16f603142ee81aa81cf02dc28986f481bf026c03f8013084e05241ee81eb077e0f0c225862701aa109c225857509d6035c239830f014601e418f85850505035e2758d5f0332399204dc07f09d6004c0ac815b07c2126c02080650292324c175809b064e0a0c23582a504f208a410f80d10116051c38180c50a2602940698d81171503460f58c5503ba144c476815f121d033666e83f481570f14055409f8b26168a03fc07f013e0dac649856707fd027e0098429013d02ae084858a813f01fc2b380958f0610ba03fc01302a601fc009404d807e0132049c125085501fe0a481c280df0dac61a842a80733b1c27e403387820f1c149834080471fdc42680330eb1004e009845708aa) (ReplayFast.packedGroup 6 0x189200dc0b90036056c0a48153012a00c4001853907fa271446e888d124a251c07683950395006e25e809500060a5426680511d6e006a05cc0310de5000600189c300022232018c569002600c405c814d089e38aa05cc15300631e64018405d86e2192c02a80108063159c02e8003052a00c405c8155115902e620480b8806315a402e8013089e1ad41f381290062000c14a88ad028a097407540318ad2004c02e844f0d6a00c402e89810ad2004c49f85670006115c22c82c3136a0b2401f80070aba00bc4ca811f184a08a43da896b19e608bc47f40b98172159a00dc01b100902e605c805d00060a54457845708b215a400982c308aa36b424f84af07ce072409e844f022e055401d87d1000a096208bc003005e24fc4ca811f0375044e297852908aa204202ec5670ad20174009845508ae127c2408373085216d202ec05d0acd006e00184550035044608d811f119501766e487990ad2056c25e8003052a133475b828304c2044c002811100b9044e001829508aa1f44690865e8223115422b830281db14bc298842b06d6110c07640b1800e24ac05888728173001c49d80b912550436086860503a62532086c60512e1042602a83728177003c1dd80ba820b003c36c848b0db903ce02c84a081d303a4497811711c503a608a811f11dd039e32d879681c72e641178b8481c3157c2b18c048197003c1dd80cb04d21ea206fc4570aee0bcc6954005800a0032010c10b021a00840718d9681b737c4144831080ef01dc00740d9802615a206bc37d075903561dd880481a7125c23640d190522bb2066c1e70359032e00783bb0e8d02d62998375056e155c31a866b016903160f685731d2500e62a2803880d71b94130806a818715cc10c85470f2502d61238186815f0bec3d940ad8432092a055c55f0ac22ffa019c53f006502a62a0853d0eed029e63b883a814b156c10d8688805309ac0148676814716443d9409f8552138a036c4f9186201b2045cc03164208bc5ec40198032022c5d2409b811e2ce40c18ad2812b14bc2d3800280e714c429783a68033022c0394015802a00640f88d628127024c0b182dc81272d840b68a4e8117022c4118ae502e22b6a047c17702fa2bba045c16302be2c82040c68f144101fe4fe868b13ad01f65478b2102ce2e9203dc7e9103a10e43fc40778eb6163c3ac40758efe1e042c8877a80e72d0c0ba8af880df29ac57f816716fd01b6135869280d30dfc0d3840a80c72b2c60182231785014e530817f15f1013613b8c77048212c4122403b80060c1c180888480731aa42fc86ab193e06942328c29044d00de01b88cf174500de01b816902ce2a3201bcb1f02da28da01ac00305aa0b244dc401b90660a6c3e840138036004c001845507ba001440286e310660a6c3e884270dad006e1ee8013000a1ecc40288450a7e209c20b8455106613842be869d0bf21a7c64f845510661c94690877b08c6089424380d880270014422801b00261ecc105827b1d6a1d54392884704ea07bc274877b05420bfc30984130be230dc67d87f28037006c21683dd000a1ecc4028827108a04cc20b8519184e1d5200dc00507ba201400988270f66211420b853f1a2e09ec2c587250036211a019c5410ed5004e009803507ba00140198ebb02921902019cc9319222114683803700661d243f387ab092609a43464033992600ca01bc7ad0ee61d3c13482fe806b0f740028805002600d401b8c93000a00ce39287f30066209a01bc005108900d62208034805330c427c401387ba001400980390f661dec40288450e4a1f442a082190836008e13680888027008c1ee800500721ecc3bd8805108a1c942a0821900263a1c4138417003700dc0444013800a1c9427483dd100a1ecc3f982b9104e00d4213866f085a0f0c097814504da00a4243801b0025008e01183dd000a0dac0498c37192200e442287b3104e1dec40287250fa2150410c829f0b02022201cc005108d00ce27483fa80531ecc39287f30d4a07b412d8613190217c435682571076120c0db8e9f0ea9008e2b383e107ba008c01481e70bce365466e81ad09d6125c1fa801900420d3c0328e7109a21324186833d0192067c0ae40298046121c002802902a202641758039065600cc14c86e31c8900e62758033802600cc3d9803784d61d52019c7bf04d21d72014c02307c20f74002828304c200a40198299092e199441d80370aee0e1461b831b19ca04dc1b8842d025e01540878797108e095c3538c2f19ea1eca01bc03706d21b8c6a04037908e15443f987b3104e1dec4028845086608640cd4033890e004a014c1d704c2121c00280128047121c1f083dd000a104c18c831302a6109c141826100260a6424b8e65003201941b4883b004615443f9882704fe2012011c75d0f0a218c3df872d09d20bfa009c7b30ef61c943728832800b001400984c504f61e642c4805d013e0cca009c02300520014649827b002500a60118c9304e200cc0148005050209ec0118093006e0f141e18633074230dc648814305be21ac39d850f055639941aa81e9093e141c03e403782020f1c0a18149186e32441b14033800a008c01482eb050200cc1e283c306ae00f401b4033800a008c01482eb050204041ac83c7007a02ca011c00504f600ec011800504f60a04014804d078a00cc2ba8c771d6a)))) (q (q (ReplayFast.packedGroup 6 0x209c21a87f281a32cb423d8b28819702bc3de40c98fe620ec3aa838b102d01060c08040818f213421d881a804b00941db407b889a01ec5d9402d825200b2052c3770a86029202cc42300b100ae01586e480ab0154018402b834a13942a281ed0432184c3088c9f0bd217e42328cbb03ea0b3c11382d503b200aa008cc330cca004201cc4510d52192401c40c59a3e39840ae407380e6003a056c26d026602b2039c77109ee16543bf87b704320ffc394820d00e620fc2828c77046e098413d827d0cb619dc2a7824d0c2603145c585f1046a059c69a40738ee21654394820d09be0ffc00287b703de1dfc10c80730a7611d423c865b046e09dc25d8509018e158c064869108de079407240c984d22f92063c05b0bf60684733846f1866359c0f48ebf17b90316670842d0a0a07bc30085fd056a30bc3fb8d111d6620aa039c595106e16543bf84910e52100405540658862156c2b680730af2019205ec0c9008d019610d826506f612cc032837b1da5026e04d8c6880372aec3478a1502d6006a05dc2a909d631a46b7832a80233684008405985de01641f18cc4814b15cc052404f84f6013a01bc0370285013e2ba804e81730f8c02340b582621e5a058c8410b2220fa055c7710ea9027e39585910e51026e1b48046812b13ac1548d9f188a0bac214832b18e6031c251804707c63462049c24504cd023e13482e5086a04cc24985210a2e1474291841480cb10c4736401f886e209a000c001003d0166000809e80af000421040458002011202ac001043d011e00080648087010c31f80e280870344577404182d6295a000c34b00861bbc0208109077a0164375800108ba011c1d886e3093e00342b282fa8003010402a842906e2142402b84eb0552000407d405780ae015402c8c88808f011c1b286d0808f0bec37140438086016a000c57500020102021c6ef008201541b88c930d6a15a2020c38d008e010404a808f0dc61b242848443088a016402b80550e1608dc04980430d821b4436a86bd0266040c56d8ae104f6144c56b40958d661b8c36086eb077a1b74229804300b2136c24983c90daa1af419d821b07161b42049c6b30d82098c1de804300b20f2435e408f82021b22043c5471d450206356818a80e704cc1bd821b04ca03fa033c73311120b62030c12f051e389202ec0db0ad5000e00187a8806715fc0194051801a15a2001c76b000600ce1c788048007201402888090e8e00cc0f780610cee184c02e88030a0a338411b842d0f22065440082b508a21f946498eb30ff6000c3fe405d90121d1c03086770c261c6c17f841303de03c43c882370ca609dc284842d0fca06fc3fe8cff00b90186134874680a3032c38d874700a21e4411b865304ee1424282842d0fca200c02e84531d6a124c3fe4051801e1d1c10c824d00a2200c2468c7e80a3003c3a381ef0432338421686770a0a09342a786130c2217fc0288233056a040c0db87e518ca1fea02ec80504ee1fec71b8c771d661d1c3b588030fca017409787a90ae607bc13483370f8e339433b80b50c2101763f28747012e1dac02e87a903de09a410c85cf01fa013202ec7e50e8e06343d481ef04d2062428d8c52803313ec22982e50ae613a40f6889b018a18c434c83f7198d004615f8484800f0064008800680a3153c3344015995e1a6a000c0010029013e00083168093000428040458002043a01fc0011c2100ee0008d8a806b00046b14031800219ea012c00101b9007e00f802505ea12a2017c289079d00b60008e1c804f03840558c148037020455d40078032001c04d882315b500460b8809a80130024008817d02e2061451e40118012024c5a1817914c10026008801b00122ce200dc16502de2912008c0931749002e65a81d4800f0594047400384ca0f2a000c003020e04b4000803107da053422740038062115c0018045008e03cc00387570db9001e001803108aa115c0828003006203cc02189030082059c45b4003800200c4001829508aa12f422d800b006a001c12e84b90036113c0088cf9118200bc7298397128e0ac46d9876c803704ac71440118002001c00582f9006a00c422a8457089e02ec00080310006113c67c83ed005e04a446e890302d60dbc4e58dc11371001e016803b006a001c013800300360c1c4398001089e01740088141068e0124438403b806a001c016803b003500b60008007004e055422740278062115422b80ba800f00d400580010006116c22c802d0722113c05c8947000e03dc013806702aa223418380870b62323431085d3007e001c0c7403f8006013c08a829d12060a1c2cd89b8805b00d4005800100620f946768cf9005e00b44e1836d186e3242016c03100060c040164035817200044e480310a7100be01884a08017000401884570a5201cc22a80bb017214a40008073000600bc22a84bd08ae27244a389c5000e0b4c1c9812110021b2c36b87fd1012324420c8251006a0f640058431076226e416389ca806b115422d81c9034606c44ae401b8062115c22a80bd0fb620643f04001800200c4262858707f900060008031098a09ec0a5400182b2054c00d80b902b637040188455006a06bc0898dd900c235dc67c83c5072210a407483730a72000201ac0b1006a00c4001829508aa04343238539022223744c4895d137236ec446803f03e6) (ReplayFast.packedGroup 6 0x840e6809d003a01e41f381ad002a009440f80290efd00be13d8577084e395c01f80490042009e6f58582804713cc2d78c810102352a007c00d04c220843e0875f004e003c39786130045009e1bb850710c2114c2ab87c101861e22007c5f10bd200343e0875f03de13dc2b9882107ca003c3978027040618440db878904320bf4043885b1cee2182013c72f004736443c440138faa004c01187d680271e94009802f00121f24039802700ca1e3a017c7a50026002426d8c930e7a023c3e1401380261f2a011c7d50b220022010c23d013e007e10683148027002403980090026014200bc01701ea05ac068401589da037c6d540118022005200cc83100f500460088023145e05bc577401580fa0d340294011804605c40c28a24801f01c43974009802200241f78015001e38dc3cb884500ca1eca008c817001f003c4228011003230440574011801e0054649800907de21142bd80db0022037200cc00907de005400f884500423b0c13080190155008609980208047060c02040218a32096c25582e2802b211c2bf802101d2211468180091822019c40b80ad0ef500260118827001e0054004825f102e1ecc3f9803504361d5406480970a0607bc06782e7036e0182011c07f108e008c00a8817087600242aa821b104e01a4097806d0ea900564138037004203a40048015087e0e14114803d07ba159401884250752337c184802e806300242118015087e00440188215006e21142b688470fe61dec39288330152155401c8cc2807b00dc0214015806e21140c98229007a30d400a83cc8087064c422403d806e211401e83dd032500f601b8845007a0f340c9403d845200dc42283090326317c02e4037801e109475d40098012209c0078797084a00f401b8844807b09dc67f40379822064a004c009104d00d621c87f2801f008400140098f2e205c3bd87b3001e211c21d85530011003e40b802100061dec3d98277004e097c00787f30eaa09a40f785030cee184c053866d0042000c42284530d0a03bc2438911188a1f42011c02101d1004e070801307e5008601080230722016c013c2770031008601088450a7e1ecc3aa879704c6211410d80890e49008e42387b30ef6086401088450a7e008c3924021908a105c413841b0fa2104c0108ec5102e3acc01b839100b609dc3aa87b30f2e310c10d80c90c220654052883280431c94422877b0826105c41387b3108e00dc130841b0fa20bbc1c880d50a7e15b46c88c810d5a00d401088170d2e10b40138754806b211420b88270f66211c20d87d10a3e0ddc01a4037908a0e4402d853f0ada1ecc00c88470e4a00dc40b837700421dea01bc39101b2016a01ac3b5102e3a1c3f94025892e11bc23884bb08fd00862a982190959004662280351866079c0d680370552004401082ef08520ebc33a80b9011a0cb404c873b02b9008601a8020802300d401282a909d6034c0084035806e30cc62281e7055213ac1758429012a31a41958d8d0a0e065c2958034806f00dc1758c33188a079c21480f9013500de0128037186631140f384a300230ff42828010806f30cc62281e700b20094154842901f2011c046832d017a03042238141018a02ca012c37d09d630cc62282a908521a540f380d707be011c046832b055a0bc41768045004900ce019880e805702c466c8838804310a405d401981b200142b480e50505001e1418005800a001c3dc8d65000a001c3dc800504f6008400380750416017c423809f0eb619dc30985e905fa20e466c801910820b5c05a4021800a0ff200cccd90532090406c8020800f019c0028007085a00ac2ae8018805700ac0028007085a082c01b800f00ea07b413684b50c2632042f486ad1976095c01e80b119b220da01ec0e319b2215201bc729005700ac2c88724805707b41368005000e10b41058591001e01d425a8613190217a43568cbb04ae34c2013c5910dc2003c01482a10aaa15440158d30803315241eb802900ed00260148754800b001c002855d04f631dc1408009009a01cc055805f01961a441348085004d0026002855d01ce00142ae827b18ee006475a8c9300e6002200cc0050aba09ec63b80ab04de017c34883eb004d001613d8c77001e1624284804f0ad2004c00282c5102e1d5441d87f3056e025c54482690f650026065883b0fe6211439288270ef6152c29b82190031001e13d858b00be018c13d82810012001c0a0814900ea010c0f0804b1b42015c52a801b006e16ec111803d02de05ac5134043850209ec031805f0012001c12280b504ce010c045816f02d6393451740098216347c00480bf0c5901fe3dc806781461eda031c0d907f900f6140827b00c600240a2806f003601f452a807f00ce088c18287610eca09b401e858d0f01018e13d80a10096024c03140a1817e37fc050400b825a064413e80e519ce0f9c0a9813f00d2069c2e580eb0a5a2694005823f04cd03ae09683e719ce064413e802d03f2039409f80690b96054c0a681a7008e159c0f3826700c7018c03a40e5827e38ac13e80e481d300cc40640e39076095c43140d181c60342072cd0d0b12132471240e386a20c1c18089e881c3110432980150c81037641987550fe6209c06e87b280d3109403440a588a2029206ec4e1011d036e20c873f0f4a023c3e2401f803e036c649884681b7)) (q (ReplayFast.packedGroup 3 0x34fc3ef80150826009400580031cae3a14002800d016e144c0078018803b002c0128007000615dc006844d0092009c20984271d0a003e005800704c2003404f807500fe07b40dc800f0065000e0058025025e01cc006800704c2027c03a807f062a352c67482190ae6000c0118611003a021c0154025801600340038279084a00340348025001605040038261090e04dc0978055024e027c03a807f062a149c0118838804b159c039401d995a01aa00bc00904f600340418c3f062a027c10680b71996053a00ac01702520312007c0090aee00ec61f800b001a0f942da8261018e003c13d807f062a008c097802f06e6) (q (ReplayFast.packedGroup 2 0x34002800f002202cc52a827b02821cec03981bd0036157406687ff0b9601ba007c00b000e0984048800d013e01d403f8d910c2617c41028314800b000c000800d0b96001404f802d003e261a001c001001a1122000c00b001a00940018001000a020c0104001804a020c001800b003a000472b82ab0026) (ReplayFast.packedGroup 0 0x2403980090ad2036400580070002000c005801680030e4400180010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19889 : (runProg 6 (evenMask 217) (s19889,get4 s19889 0) p19889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6095 := (m.poolC false [6, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h92 h94 h96 h100 h112 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19889 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5768 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,Z6821,Z1146,Z1146⟩,⟨Z2321,(R Z7701 u92 92),Z2321,Z2321⟩,Z3577⟩,⟨⟨Z225,Z5998,Z225,Z225⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z6986 u92 92),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R Z2661 u123 123),Z3828⟩,⟨⟨(R u15 Z506 15),Z6220,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1935,Z7215,Z1935,Z1935⟩,(R u53 Z2821 53),(R (R Z5083 u86 86) u90 90)⟩,⟨⟨(R u15 Z723 15),Z6478,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u121 Z2117 121),Z7411,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3221 64),(R (R (R Z5402 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5816 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6898,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2374 u14 14) u48 48),Z7840,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3635⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z6056,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1736,Z7041,Z1736,Z1736⟩,(R Z2716 u100 100),Z3879⟩,⟨⟨(R u4 Z564 4),Z6280,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1968,Z7262,Z1968,Z1968⟩,(R u57 Z2926 57),(R (R (R Z5172 u48 48) u86 86) u112 112)⟩,⟨⟨Z864,Z6578,Z864,Z864⟩,⟨Z2175,Z7455,Z2175,Z2175⟩,Z3351,Z5496⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5846 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1390 u92 92) u123 123),Z6920,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2439,Z3718⟩,⟨⟨(R u68 Z367 68),Z6110,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1814 u100 100),Z7111,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u117 Z2740 117),(R (R (R Z4396 u48 48) u93 93) u112 112)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z6336,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z2008,Z7303,Z2008,Z2008⟩,(R u57 Z2953 57),(R (R (R Z5261 u48 48) u87 87) u112 112)⟩,⟨⟨(R Z964 u87 87),Z6664,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2219,Z7535,Z2219,Z2219⟩,Z3413,(R (R Z5586 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5868 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1553,Z6943,Z1553,Z1553⟩,Z2581,Z3775⟩,⟨⟨(R u65 Z424 65),Z6173,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u53 Z1879 53),Z7182,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2758 53),(R (R (R Z4659 u48 48) u112 112) u120 120)⟩,⟨⟨(R u15 Z707 15),(R Z6406 u92 92),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2033,Z7367,Z2033,Z2033⟩,(R u64 Z3070 64),(R (R (R (R Z5333 u48 48) u90 90) u93 93) u112 112)⟩,⟨⟨(R u68 Z1002 68),Z6748,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2278,(R Z7640 u92 92),Z2278,Z2278⟩,Z3503,(R Z5698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5772 u48 48) u112 112) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1155,(R Z6836 u92 92),Z1155,Z1155⟩,⟨Z2342,Z7772,Z2342,Z2342⟩,Z3585⟩,⟨⟨(R Z254 u14 14),Z6018,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u65 Z1689 65),Z7002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2667,Z3837⟩,⟨⟨(R Z540 u79 79),Z6238,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1945,Z7229,Z1945,Z1945⟩,(R u117 Z2846 117),(R (R Z5088 u86 86) u93 93)⟩,⟨⟨(R u15 Z729 15),Z6486,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u121 Z2125 121),Z7419,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3259 u123 123) u128 128),(R (R Z5417 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5820 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1341,Z6904,Z1341,Z1341⟩,(R u78 Z2392 78),Z3644⟩,⟨⟨(R u4 Z339 4),Z6078,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1755,Z7050,Z1755,Z1755⟩,(R u53 Z2724 53),Z3883⟩,⟨⟨(R u68 Z581 68),Z6298,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1974,Z7268,Z1974,Z1974⟩,(R u121 Z2939 121),(R (R (R (R Z5176 u48 48) u86 86) u112 112) u126 126)⟩,⟨⟨Z888,Z6606,Z888,Z888⟩,⟨(R Z2185 u122 122),Z7461,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3357,(R (R (R Z5544 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5850 u48 48) u112 112) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1396,Z6925,Z1396,Z1396⟩,(R (R Z2450 u79 79) u112 112),Z3727⟩,⟨⟨(R u68 Z378 68),Z6122,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1822 4),Z7141,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2744 117),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z6350,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z2013,Z7314,Z2013,Z2013⟩,(R u57 Z3000 57),(R (R Z5273 u87 87) u120 120)⟩,⟨⟨Z970,Z6694,Z970,Z970⟩,⟨Z2233,Z7574,Z2233,Z2233⟩,Z3420,(R (R Z5673 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5942,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u15 Z1567 15),Z6953,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2599,Z3786⟩,⟨⟨(R u65 Z431 65),Z6185,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1893,Z7189,Z1893,Z1893⟩,(R u53 Z2762 53),(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨(R u15 Z711 15),Z6430,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2060,Z7384,Z2060,Z2060⟩,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z5368 u90 90)⟩,⟨⟨(R u68 Z1015 68),Z6758,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2292 u100 100),Z7657,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3531,(R (R Z5718 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5789 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1203 u32 32),Z6872,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2347,Z7784,Z2347,Z2347⟩,Z3593⟩,⟨⟨Z281,Z6034,Z281,Z281⟩,⟨(R u65 Z1700 65),Z7023,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2677,Z3854⟩,⟨⟨Z546,(R Z6250 u92 92),Z546,Z546⟩,⟨Z1957,Z7235,Z1957,Z1957⟩,(R u64 Z2877 64),(R Z5127 u86 86)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z6510 u92 92),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2136,Z7428,Z2136,Z2136⟩,(R u64 Z3266 64),(R (R Z5466 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5838 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1358,Z6909,Z1358,Z1358⟩,(R u15 Z2414 15),Z3661⟩,⟨⟨(R u4 Z346 4),Z6088,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1763,Z7064,Z1763,Z1763⟩,(R u53 Z2729 53),(R (R (R Z4226 u48 48) u87 87) u112 112)⟩,⟨⟨(R u15 Z612 15),(R Z6308 u92 92),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1982,Z7281,Z1982,Z1982⟩,(R u121 Z2943 121),(R (R (R (R Z5201 u48 48) u87 87) u90 90) u112 112)⟩,⟨⟨(R Z914 u90 90),Z6622,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2189,Z7475,Z2189,Z2189⟩,Z3375,(R (R (R Z5567 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5855 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1418,Z6932,Z1418,Z1418⟩,(R u57 (R u53 Z2512 53) 57),Z3737⟩,⟨⟨(R u1 Z389 1),Z6138,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1831 4),Z7167,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2749 117),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z6370,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z2023,Z7335,Z2023,Z2023⟩,(R u57 Z3010 57),(R (R (R Z5292 u48 48) u87 87) u112 112)⟩,⟨⟨(R u4 Z980 4),Z6716,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2241 u123 123),(R Z7584 u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3465,(R (R (R Z5689 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5966,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1571,Z6967,Z1571,Z1571⟩,(R Z2610 u122 122),Z3799⟩,⟨⟨(R Z462 u14 14),Z6197,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u117 Z1907 117),Z7194,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2807 53),Z4674⟩,⟨⟨(R u15 Z715 15),(R Z6450 u92 92),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7393,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z5390 u48 48) u90 90) u112 112)⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z6773,(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2297,Z7670,Z2297,Z2297⟩,Z3540,(R (R Z5732 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5799 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1242 57),Z6886,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2356,Z7792,Z2356,Z2356⟩,Z3613⟩,⟨⟨Z304,Z6044,Z304,Z304⟩,⟨Z1726,Z7032,Z1726,Z1726⟩,Z2701,Z3873⟩,⟨⟨(R u4 Z555 4),Z6268,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1964,(R Z7245 u92 92),Z1964,Z1964⟩,(R u57 Z2917 57),(R (R (R Z5141 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z6524 u92 92),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2163,(R Z7435 u92 92),Z2163,Z2163⟩,Z3331,(R (R Z5491 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5842 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1378,Z6914,Z1378,Z1378⟩,(R u15 Z2419 15),Z3686⟩,⟨⟨(R u4 Z353 4),Z6095,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1787,Z7076,Z1787,Z1787⟩,(R u53 Z2736 53),(R Z4310 u90 90)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6324,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2002,Z7298,Z2002,Z2002⟩,(R u57 Z2949 57),(R (R (R (R Z5228 u48 48) u87 87) u93 93) u112 112)⟩,⟨⟨Z930,Z6646,Z930,Z930⟩,⟨Z2210,Z7486,Z2210,Z2210⟩,Z3382,(R (R (R Z5571 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1470 u30 30),Z6938,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 (R u117 Z2550 117) 121),Z3743⟩,⟨⟨(R u65 Z415 65),Z6158,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1837 4),(R Z7177 u92 92),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2754 53),(R (R Z4652 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z6390,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z2027,Z7341,Z2027,Z2027⟩,(R u57 Z3014 57),(R (R (R (R Z5296 u48 48) u87 87) u112 112) u126 126)⟩,⟨⟨(R u4 Z987 4),Z6733,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2264 u48 48),Z7602,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3475,Z5693⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5978,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),Z6978,(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,Z2634,Z3809⟩,⟨⟨(R u78 Z479 78),Z6212,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1924,Z7199,Z1924,Z1924⟩,(R u53 Z2817 53),(R (R (R (R Z5066 u48 48) u86 86) u87 87) u112 112)⟩,⟨⟨(R u15 Z719 15),Z6469,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u57 Z2089 57),Z7402,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3170 64),(R (R (R Z5398 u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1101 u30 30),Z6787,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2316,Z7682,Z2316,Z2316⟩,Z3566,(R (R Z5737 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5769 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1151,Z6823,Z1151,Z1151⟩,⟨Z2325,(R Z7702 u92 92),Z2325,Z2325⟩,Z3579⟩,⟨⟨Z228,Z6002,Z228,Z228⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z6988 u92 92),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R Z2663 u123 123),Z3830⟩,⟨⟨(R u15 Z512 15),Z6226,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1937,Z7220,Z1937,Z1937⟩,(R u53 Z2822 53),(R (R (R Z5084 u86 86) u90 90) u120 120)⟩,⟨⟨(R u15 Z724 15),Z6480,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u121 Z2119 121),(R Z7412 u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3237,(R Z5407 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5817 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1302,Z6901,Z1302,Z1302⟩,⟨Z2379,Z7849,Z2379,Z2379⟩,Z3639⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z6058 u92 92),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1743,(R Z7042 u92 92),Z1743,Z1743⟩,(R (R Z2717 u100 100) u120 120),Z3880⟩,⟨⟨(R u4 Z566 4),Z6284,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1971,Z7263,Z1971,Z1971⟩,(R u57 Z2927 57),(R (R (R Z5173 u48 48) u86 86) u112 112)⟩,⟨⟨Z877,Z6581,Z877,Z877⟩,⟨Z2177,Z7457,Z2177,Z2177⟩,Z3352,Z5500⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z6921 u92 92),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,Z2441,Z3719⟩,⟨⟨(R u68 Z371 68),Z6112,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1815 u100 100),Z7112,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u117 Z2741 117),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨(R u78 Z685 78),Z6338,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z2010,Z7304,Z2010,Z2010⟩,(R u57 Z2954 57),(R Z5263 u87 87)⟩,⟨⟨(R Z966 u87 87),Z6666,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2220,Z7536,Z2220,Z2220⟩,Z3415,(R (R Z5656 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5871 u120 120) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1564,Z6944,Z1564,Z1564⟩,Z2582,Z3778⟩,⟨⟨(R u65 Z427 65),Z6174,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u53 Z1883 53),Z7184,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u53 Z2759 53),(R (R (R Z4660 u48 48) u112 112) u120 120)⟩,⟨⟨(R u15 Z708 15),Z6418,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2042,Z7371,Z2042,Z2042⟩,(R u64 Z3071 64),(R (R Z5339 u90 90) u93 93)⟩,⟨⟨(R u68 Z1006 68),Z6749,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2284,(R Z7641 u92 92),Z2284,Z2284⟩,Z3505,Z5699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5773 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z6852,Z1182,Z1182⟩,⟨Z2344,Z7777,Z2344,Z2344⟩,Z3586⟩,⟨⟨(R u78 Z263 78),Z6020,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u65 Z1692 65),Z7003,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2668,Z3839⟩,⟨⟨(R Z541 u79 79),Z6242,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1952,Z7230,Z1952,Z1952⟩,(R u64 Z2868 64),(R Z5090 u86 86)⟩,⟨⟨(R u15 Z731 15),(R Z6498 u92 92),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u121 Z2126 121),(R Z7423 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3260 u123 123) u128 128),(R (R (R Z5424 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5821 u48 48) u112 112) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1346,Z6905,Z1346,Z1346⟩,(R (R Z2395 u112 112) u126 126),Z3645⟩,⟨⟨(R u4 Z340 4),Z6081,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1760 u100 100),Z7053,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u53 Z2725 53),Z3884⟩,⟨⟨(R u68 Z587 68),Z6302,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1975,Z7272,Z1975,Z1975⟩,(R u121 Z2940 121),(R (R (R Z5177 u48 48) u86 86) u112 112)⟩,⟨⟨Z890,Z6610,Z890,Z890⟩,⟨(R Z2186 u122 122),Z7462,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3359,(R (R Z5547 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5851 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1397,Z6926,Z1397,Z1397⟩,(R (R Z2451 u79 79) u112 112),Z3729⟩,⟨⟨(R u68 Z379 68),(R Z6126 u92 92),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1825 4),Z7142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2745 117),(R (R Z4563 u48 48) u112 112)⟩,⟨⟨(R u78 Z689 78),Z6354,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z2014,Z7316,Z2014,Z2014⟩,(R u57 Z3001 57),(R (R (R Z5278 u48 48) u87 87) u112 112)⟩,⟨⟨(R u4 Z973 4),Z6702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2236 u123 123),Z7575,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3422,(R (R Z5680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5954,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1568,Z6956,Z1568,Z1568⟩,Z2602,Z3787⟩,⟨⟨Z436,Z6186,Z436,Z436⟩,⟨(R u117 Z1900 117),Z7190,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2785 117),(R (R (R Z4668 u48 48) u112 112) u126 126)⟩,⟨⟨(R u15 Z712 15),Z6434,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7385,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R Z5375 u48 48) u90 90) u112 112)⟩,⟨⟨(R u53 Z1027 53),Z6760,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2293 u100 100) u112 112),Z7661,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3534,Z5724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),Z6878,(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2348,Z7788,Z2348,Z2348⟩,Z3594⟩,⟨⟨(R u15 Z289 15),Z6038,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1706,Z7024,Z1706,Z1706⟩,Z2680,Z3861⟩,⟨⟨(R u4 Z548 4),Z6262,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1961,Z7236,Z1961,Z1961⟩,(R u64 Z2879 64),(R Z5129 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z6514 u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2147,Z7430,Z2147,Z2147⟩,(R u64 Z3269 64),(R Z5479 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1363,Z6910,Z1363,Z1363⟩,Z2415,Z3675⟩,⟨⟨(R u4 Z347 4),Z6090,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1764 u100 100),Z7070,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u53 Z2731 53),(R (R (R Z4228 u48 48) u87 87) u112 112)⟩,⟨⟨(R u15 Z615 15),Z6318,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1984,Z7287,Z1984,Z1984⟩,(R u121 Z2944 121),(R (R Z5208 u87 87) u93 93)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6630,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2198,Z7476,Z2198,Z2198⟩,Z3376,(R (R (R (R Z5568 u48 48) u93 93) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5856,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1419 u32 32),Z6934,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3738⟩,⟨⟨(R u1 Z392 1),Z6142,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1833 4),Z7173,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2751 117),(R (R Z4622 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z6374,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z2024,Z7337,Z2024,Z2024⟩,(R u57 Z3011 57),(R (R (R Z5293 u48 48) u87 87) u112 112)⟩,⟨⟨(R u4 Z982 4),Z6719,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2242,(R Z7586 u92 92),Z2242,Z2242⟩,Z3470,(R (R Z5690 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5970,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u15 Z1572 15),(R Z6971 u92 92),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R Z2611 u122 122),Z3801⟩,⟨⟨Z464,Z6202,Z464,Z464⟩,⟨(R u117 Z1911 117),Z7195,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2808 53),Z4690⟩,⟨⟨(R u15 Z716 15),Z6458,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7395,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5393 u90 90) u120 120)⟩,⟨⟨Z1088,Z6775,Z1088,Z1088⟩,⟨Z2299,Z7671,Z2299,Z2299⟩,Z3543,(R (R (R Z5734 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1248 57),Z6889,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2365,Z7805,Z2365,Z2365⟩,Z3620⟩,⟨⟨Z311,Z6046,Z311,Z311⟩,⟨Z1729,Z7034,Z1729,Z1729⟩,Z2707,Z3875⟩,⟨⟨(R u4 Z557 4),Z6270,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1965,(R Z7246 u92 92),Z1965,Z1965⟩,(R u57 Z2918 57),(R (R (R Z5150 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z6526 u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2164,(R Z7438 u92 92),Z2164,Z2164⟩,Z3337,(R (R (R Z5492 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1379,Z6915,Z1379,Z1379⟩,(R u15 Z2420 15),Z3690⟩,⟨⟨(R u68 Z361 68),Z6102,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1788,Z7079,Z1788,Z1788⟩,(R u117 Z2737 117),(R (R Z4342 u48 48) u112 112)⟩,⟨⟨(R u78 Z679 78),Z6326,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z2003,Z7299,Z2003,Z2003⟩,(R u57 Z2950 57),(R (R Z5234 u87 87) u93 93)⟩,⟨⟨Z935,Z6658,Z935,Z935⟩,⟨Z2212,Z7506,Z2212,Z2212⟩,Z3384,(R Z5576 u93 93)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5862 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1471 u30 30),Z6939,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 (R u117 Z2551 117) 121),Z3749⟩,⟨⟨(R u65 Z418 65),Z6160,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1838 4),Z7179,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2755 53),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z6392,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z2028,(R Z7347 u92 92),Z2028,Z2028⟩,(R u57 Z3015 57),(R (R (R Z5297 u48 48) u87 87) u112 112)⟩,⟨⟨(R u4 Z989 4),Z6734,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2266,Z7627,Z2266,Z2266⟩,Z3489,(R Z5694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5982,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6979,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2635,Z3823⟩,⟨⟨(R Z490 u90 90),Z6213,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1929,Z7200,Z1929,Z1929⟩,(R u53 Z2818 53),(R (R Z5073 u86 86) u90 90)⟩,⟨⟨(R u15 Z720 15),Z6470,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u57 Z2095 57),Z7405,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3172 64),(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120)⟩,⟨⟨Z1134,Z6789,Z1134,Z1134⟩,⟨Z2318,Z7685,Z2318,Z2318⟩,Z3568,(R (R Z5754 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1153,Z6825,Z1153,Z1153⟩,⟨Z2334,(R Z7703 u92 92),Z2334,Z2334⟩,Z3582⟩,⟨⟨(R Z249 u14 14),Z6006,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1659,(R Z6989 u92 92),Z1659,Z1659⟩,(R Z2665 u123 123),Z3833⟩,⟨⟨Z517,Z6234,Z517,Z517⟩,⟨Z1939,Z7221,Z1939,Z1939⟩,(R u117 Z2843 117),(R (R (R Z5086 u86 86) u90 90) u126 126)⟩,⟨⟨(R u15 Z725 15),Z6482,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u121 Z2121 121),Z7414,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3257,(R (R Z5414 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5818 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1310 u30 30),Z6902,(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u78 Z2381 78),Z3641⟩,⟨⟨Z334,Z6070,Z334,Z334⟩,⟨Z1744,Z7044,Z1744,Z1744⟩,(R (R Z2718 u100 100) u120 120),Z3881⟩,⟨⟨(R u68 Z574 68),Z6286,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1972,Z7265,Z1972,Z1972⟩,(R u57 Z2928 57),(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120)⟩,⟨⟨Z882,Z6592,Z882,Z882⟩,⟨Z2180,Z7458,Z2180,Z2180⟩,Z3353,(R (R (R Z5525 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6923,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2444,Z3721⟩,⟨⟨(R u68 Z372 68),Z6114,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1816 u100 100),Z7115,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u117 Z2742 117),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z6340,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z2011,Z7305,Z2011,Z2011⟩,(R u57 Z2955 57),(R Z5267 u87 87)⟩,⟨⟨Z967,Z6682,Z967,Z967⟩,⟨Z2222,Z7561,Z2222,Z2222⟩,Z3417,(R Z5659 u120 120)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z5923,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u15 Z1565 15),Z6947,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2585,Z3780⟩,⟨⟨(R u65 Z428 65),Z6178,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u53 Z1885 53),Z7185,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2760 53),(R (R Z4661 u48 48) u112 112)⟩,⟨⟨(R u15 Z709 15),Z6422,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z2052 u48 48),Z7377,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z5356 u48 48) u90 90) u112 112)⟩,⟨⟨(R u68 Z1008 68),Z6752,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7655,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3528,(R (R Z5710 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5785 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1186,Z6860,Z1186,Z1186⟩,⟨Z2345,Z7779,Z2345,Z2345⟩,Z3589⟩,⟨⟨(R u78 Z269 78),Z6022,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u65 Z1694 65),Z7005,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2671,Z3840⟩,⟨⟨(R Z544 u79 79),Z6246,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1954,Z7232,Z1954,Z1954⟩,(R u64 Z2874 64),(R (R (R Z5095 u48 48) u86 86) u112 112)⟩,⟨⟨Z758,(R Z6502 u92 92),Z758,Z758⟩,⟨(R u121 Z2128 121),Z7426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3263 u123 123),(R (R Z5429 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5822 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1347,(R Z6906 u92 92),Z1347,Z1347⟩,Z2401,Z3649⟩,⟨⟨(R u4 Z341 4),Z6082,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1761 u100 100),Z7056,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u53 Z2726 53),Z3886⟩,⟨⟨(R u68 Z590 68),Z6304,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1976,Z7279,Z1976,Z1976⟩,(R u121 Z2941 121),(R (R Z5189 u86 86) u120 120)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6614,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z2187 u122 122),Z7464,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3372,(R (R Z5562 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5852 u48 48) u112 112) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1398,Z6928,Z1398,Z1398⟩,(R (R Z2452 u79 79) u112 112),Z3733⟩,⟨⟨Z384,(R Z6128 u92 92),Z384,Z384⟩,⟨(R u4 Z1827 4),Z7146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2747 117),(R (R Z4564 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z6358 u92 92),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z2018,(R Z7332 u92 92),Z2018,Z2018⟩,(R u57 Z3002 57),(R (R (R Z5285 u48 48) u87 87) u112 112)⟩,⟨⟨(R u4 Z976 4),Z6714,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2238 u123 123),Z7576,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3425,(R (R Z5687 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5958,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u15 Z1569 15),Z6957,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2607 u122 122),Z3789⟩,⟨⟨Z440,Z6188,Z440,Z440⟩,⟨(R u117 Z1903 117),(R Z7191 u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R Z2805 u86 86) u120 120) u126 126),(R (R Z4670 u48 48) u112 112)⟩,⟨⟨(R u15 Z713 15),Z6438,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7386,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u57 (R u53 Z3110 53) 57),(R Z5376 u90 90)⟩,⟨⟨(R u53 Z1032 53),Z6761,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2294 u100 100) u112 112),Z7663,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3536,(R (R Z5725 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5797 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z6884,Z1235,Z1235⟩,⟨Z2353,Z7789,Z2353,Z2353⟩,Z3595⟩,⟨⟨(R u15 Z295 15),Z6040,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1712,Z7025,Z1712,Z1712⟩,Z2690,Z3866⟩,⟨⟨(R u4 Z551 4),Z6264,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1962,(R Z7242 u92 92),Z1962,Z1962⟩,Z2882,(R (R (R Z5131 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z6518 u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2151,Z7431,Z2151,Z2151⟩,(R u64 Z3275 64),(R (R Z5488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5840 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1364,Z6911,Z1364,Z1364⟩,(R u15 Z2416 15),Z3682⟩,⟨⟨(R u4 Z351 4),Z6092,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1765,(R Z7071 u92 92),Z1765,Z1765⟩,(R u53 Z2732 53),(R (R (R Z4286 u48 48) u90 90) u112 112)⟩,⟨⟨(R u78 Z632 78),Z6320,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1995,Z7290,Z1995,Z1995⟩,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z5210 u87 87)⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z6638,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2204,Z7477,Z2204,Z2204⟩,Z3378,(R (R (R Z5569 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5858 u120 120) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1420 u32 32),(R Z6935 u92 92),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3739⟩,⟨⟨(R u1 Z395 1),Z6146,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u4 Z1834 4),Z7174,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2752 117),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z6378,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z2025,Z7339,Z2025,Z2025⟩,(R u57 Z3012 57),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120)⟩,⟨⟨(R u4 Z984 4),Z6725,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2244,Z7599,Z2244,Z2244⟩,Z3471,(R (R (R Z5691 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5972,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u15 Z1573 15),Z6973,(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2613,Z3803⟩,⟨⟨(R Z466 u14 14),Z6206,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u117 Z1914 117),Z7196,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2809 53),Z4706⟩,⟨⟨(R u15 Z717 15),Z6462,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2083,Z7399,Z2083,Z2083⟩,(R u121 (R u117 Z3142 117) 121),(R Z5396 u90 90)⟩,⟨⟨(R Z1098 u30 30),Z6781,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2300,Z7674,Z2300,Z2300⟩,Z3547,(R (R Z5735 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5801 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1276 121),Z6892,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7812,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3632⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z6050,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1734,Z7037,Z1734,Z1734⟩,(R (R Z2713 u100 100) u120 120),Z3876⟩,⟨⟨(R u4 Z560 4),Z6272,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1966,Z7259,Z1966,Z1966⟩,(R u57 Z2920 57),(R (R (R Z5158 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z851 65),Z6570,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2166,(R Z7440 u92 92),Z2166,Z2166⟩,Z3339,(R (R Z5493 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5844 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1384,Z6917,Z1384,Z1384⟩,(R u15 Z2421 15),Z3691⟩,⟨⟨(R u68 Z365 68),Z6106,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1808,Z7087,Z1808,Z1808⟩,(R u117 Z2738 117),(R (R Z4344 u48 48) u112 112)⟩,⟨⟨(R u78 Z680 78),Z6330,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z2004,Z7300,Z2004,Z2004⟩,(R u57 Z2951 57),(R (R (R Z5251 u48 48) u87 87) u112 112)⟩,⟨⟨Z938,Z6660,Z938,Z938⟩,⟨Z2215,Z7508,Z2215,Z2215⟩,Z3385,(R (R (R Z5582 u93 93) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5866 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1472 u30 30),Z6940,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2560,Z3756⟩,⟨⟨(R u65 Z421 65),Z6162,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1871,Z7180,Z1871,Z1871⟩,(R u53 Z2756 53),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨(R u78 Z700 78),Z6394,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z2029,(R Z7349 u92 92),Z2029,Z2029⟩,Z3052,(R (R Z5309 u87 87) u120 120)⟩,⟨⟨(R u4 Z990 4),Z6740,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2271,(R Z7637 u92 92),Z2271,Z2271⟩,Z3491,Z5695⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5986 u92 92),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6980,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2639,Z3826⟩,⟨⟨Z493,Z6214,Z493,Z493⟩,⟨Z1931,Z7209,Z1931,Z1931⟩,(R u53 Z2819 53),(R (R (R Z5074 u86 86) u90 90) u93 93)⟩,⟨⟨(R u15 Z721 15),Z6471,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u121 Z2112 121),Z7407,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3183 u30 30),(R (R (R Z5400 u48 48) u90 90) u112 112)⟩,⟨⟨Z1135,Z6790,Z1135,Z1135⟩,⟨Z2319,(R Z7699 u92 92),Z2319,Z2319⟩,Z3574,(R (R Z5761 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5771 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1154,Z6827,Z1154,Z1154⟩,⟨Z2336,(R Z7727 u92 92),Z2336,Z2336⟩,Z3583⟩,⟨⟨(R Z250 u14 14),Z6010,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u1 Z1663 1),(R Z6990 u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2666,Z3835⟩,⟨⟨Z535,Z6236,Z535,Z535⟩,⟨Z1942,(R Z7227 u92 92),Z1942,Z1942⟩,(R u117 Z2844 117),(R (R Z5087 u86 86) u90 90)⟩,⟨⟨(R u15 Z728 15),Z6484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u121 Z2123 121),Z7417,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3258 u123 123) u128 128),(R (R Z5415 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1313 u30 30),Z6903,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u78 Z2383 78),Z3642⟩,⟨⟨(R u4 Z335 4),Z6074,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1746,Z7047,Z1746,Z1746⟩,(R u53 Z2722 53),Z3882⟩,⟨⟨(R u68 Z577 68),Z6294,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1973,Z7266,Z1973,Z1973⟩,(R u57 Z2929 57),(R (R (R Z5175 u48 48) u86 86) u112 112)⟩,⟨⟨Z885,Z6602,Z885,Z885⟩,⟨(R Z2183 u122 122),Z7459,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3355,(R (R (R Z5535 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1393 u123 123),Z6924,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R Z2449 u79 79) u112 112),Z3722⟩,⟨⟨(R u68 Z373 68),Z6118,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1817,Z7116,Z1817,Z1817⟩,(R u117 Z2743 117),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨(R u78 Z687 78),Z6342,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z2012,Z7308,Z2012,Z2012⟩,(R u57 Z2956 57),(R (R (R Z5270 u48 48) u87 87) u112 112)⟩,⟨⟨(R Z969 u87 87),Z6692,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2224,(R Z7567 u92 92),Z2224,Z2224⟩,Z3418,(R (R Z5665 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,Z5931,Z175,Z175⟩,⟨Z1566,Z6950,Z1566,Z1566⟩,Z2598,Z3783⟩,⟨⟨(R u65 Z430 65),Z6182,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u53 Z1887 53),Z7186,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u53 Z2761 53),(R (R Z4663 u48 48) u112 112)⟩,⟨⟨(R u15 Z710 15),Z6426,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z2056 u48 48),Z7380,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R (R (R Z5366 u48 48) u90 90) u112 112)⟩,⟨⟨(R u68 Z1012 68),Z6756,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7656,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3530,(R Z5713 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5788 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,Z6871,Z1198,Z1198⟩,⟨Z2346,Z7783,Z2346,Z2346⟩,Z3591⟩,⟨⟨(R Z277 u86 86),Z6030,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u65 Z1698 65),Z7006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2672,Z3841⟩,⟨⟨(R Z545 u79 79),Z6248,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1955,Z7234,Z1955,Z1955⟩,(R u64 Z2876 64),(R (R (R (R Z5108 u48 48) u86 86) u93 93) u112 112)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z6506 u92 92),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z2131,Z7427,Z2131,Z2131⟩,(R u64 Z3265 64),(R (R Z5447 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5837 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1349,Z6908,Z1349,Z1349⟩,Z2413,Z3651⟩,⟨⟨(R u4 Z345 4),Z6086,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1762 u100 100),Z7062,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u53 Z2728 53),(R (R Z4127 u86 86) u90 90)⟩,⟨⟨Z599,(R Z6306 u92 92),Z599,Z599⟩,⟨Z1977,Z7280,Z1977,Z1977⟩,(R u121 Z2942 121),(R (R Z5192 u86 86) u126 126)⟩,⟨⟨(R Z913 u86 86),Z6618,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2188 u122 122),Z7468,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3373,(R (R Z5564 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5854,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1415 u32 32),Z6929,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2507,Z3735⟩,⟨⟨Z387,Z6134,Z387,Z387⟩,⟨(R u4 Z1828 4),Z7161,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2748 117),(R (R Z4594 u48 48) u112 112)⟩,⟨⟨(R u78 Z691 78),Z6366,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z2021,Z7334,Z2021,Z2021⟩,(R u57 Z3003 57),(R (R Z5288 u87 87) u120 120)⟩,⟨⟨(R u4 Z978 4),Z6715,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2239 u123 123),(R Z7582 u92 92),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3462,(R (R Z5688 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5962,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u15 Z1570 15),(R Z6960 u92 92),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R Z2608 u122 122),Z3792⟩,⟨⟨(R Z461 u14 14),(R Z6190 u92 92),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u117 Z1905 117),Z7193,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2806,(R (R Z4672 u48 48) u112 112)⟩,⟨⟨(R u15 Z714 15),Z6442,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7392,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5383 u48 48) u90 90) u112 112)⟩,⟨⟨(R u53 Z1038 53),Z6764,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2295,Z7664,Z2295,Z2295⟩,Z3539,Z5731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1239 57),Z6885,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2354,Z7791,Z2354,Z2354⟩,Z3596⟩,⟨⟨(R u15 Z301 15),Z6042,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1723,Z7031,Z1723,Z1723⟩,Z2694,Z3868⟩,⟨⟨(R u4 Z554 4),Z6266,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1963,(R Z7244 u92 92),Z1963,Z1963⟩,(R u57 Z2916 57),(R Z5133 u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z6522 u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2154,Z7432,Z2154,Z2154⟩,Z3317,(R (R (R Z5490 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5841 u48 48) u112 112) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1367,Z6913,Z1367,Z1367⟩,(R u15 Z2417 15),Z3684⟩,⟨⟨(R u4 Z352 4),Z6094,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1782,Z7073,Z1782,Z1782⟩,(R u53 Z2735 53),(R (R (R Z4287 u48 48) u90 90) u112 112)⟩,⟨⟨(R u78 Z634 78),Z6322,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1998,Z7295,Z1998,Z1998⟩,(R u57 Z2947 57),(R (R (R Z5215 u48 48) u87 87) u112 112)⟩,⟨⟨Z917,Z6642,Z917,Z917⟩,⟨Z2207,Z7483,Z2207,Z2207⟩,Z3380,(R (R (R (R Z5570 u48 48) u93 93) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5860 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1469 u30 30),Z6937,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 (R u117 Z2544 117) 121),Z3741⟩,⟨⟨(R u1 Z396 1),Z6154,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u4 Z1836 4),Z7176,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2753,(R (R Z4650 u48 48) u112 112)⟩,⟨⟨(R u78 Z696 78),Z6386,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z2026,Z7340,Z2026,Z2026⟩,(R u57 Z3013 57),(R (R (R Z5295 u48 48) u87 87) u112 112)⟩,⟨⟨(R u4 Z986 4),Z6728,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2245,Z7601,Z2245,Z2245⟩,Z3472,(R (R Z5692 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5974,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1586 96),Z6976,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2623,Z3806⟩,⟨⟨(R u78 Z473 78),Z6210,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u117 Z1917 117),Z7198,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2810 53),(R (R (R Z5057 u86 86) u87 87) u90 90)⟩,⟨⟨(R u15 Z718 15),Z6466,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u57 Z2086 57),(R Z7400 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R Z5397 u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1100 u30 30),Z6785,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2302,Z7675,Z2302,Z2302⟩,Z3548,(R (R (R Z5736 u48 48) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5809 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1277 121),Z6895,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2372 u14 14) u48 48),Z7837,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3633⟩,⟨⟨(R Z329 u79 79),Z6054,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1735,Z7038,Z1735,Z1735⟩,(R (R Z2715 u100 100) u120 120),Z3877⟩,⟨⟨(R u4 Z563 4),Z6274,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1967,Z7261,Z1967,Z1967⟩,(R u57 Z2921 57),(R (R (R Z5165 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z854 65),Z6574,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2173,(R Z7441 u92 92),Z2173,Z2173⟩,Z3341,Z5494⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6918,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2438,Z3696⟩,⟨⟨(R u68 Z366 68),Z6108,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1813 u100 100),Z7091,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u117 Z2739 117),(R (R (R Z4394 u48 48) u93 93) u112 112)⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z6334,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z2007,Z7301,Z2007,Z2007⟩,(R u57 Z2952 57),(R (R Z5254 u87 87) u120 120)⟩,⟨⟨Z941,Z6662,Z941,Z941⟩,⟨Z2216,Z7509,Z2216,Z2216⟩,Z3412,(R (R Z5583 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5867,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1473,Z6942,Z1473,Z1473⟩,Z2576,Z3763⟩,⟨⟨(R u65 Z422 65),Z6170,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u53 Z1874 53),Z7181,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2757 53),(R (R (R Z4658 u48 48) u112 112) u120 120)⟩,⟨⟨(R u15 Z706 15),Z6402,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2030,Z7366,Z2030,Z2030⟩,(R u64 Z3069 64),(R (R Z5312 u87 87) u126 126)⟩,⟨⟨(R u68 Z999 68),Z6745,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2272,(R Z7639 u92 92),Z2272,Z2272⟩,Z3495,(R Z5696 u126 126)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5994,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1640 96),(R Z6983 u92 92),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2660 u123 123),Z3827⟩,⟨⟨(R u15 Z500 15),Z6218,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1933,Z7212,Z1933,Z1933⟩,(R u53 Z2820 53),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112)⟩,⟨⟨(R u15 Z722 15),Z6474,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u121 Z2115 121),Z7408,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3211,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u126 126)⟩,⟨⟨Z1137,Z6803,Z1137,Z1137⟩,⟨Z2320,(R Z7700 u92 92),Z2320,Z2320⟩,Z3575,Z5762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19889 ok19889)
